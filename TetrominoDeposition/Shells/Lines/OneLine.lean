/-
Le Chen. Parts of a path near one of the lines. If the group that ends the path cannot be
continued to the preceding used launch, the path leaves the tube of its line between the two.
Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Lines.Hits

@[expose] public section
noncomputable section

open Function Set

namespace TetrominoDeposition.Shells.Lines

open Cell (AxisZ Tag)
open Diameter (splice_before_lt_after splice_restrict)

variable {X Y : AxisZ} {N : Set (ℝ × Tag)} {p : History} {a s v σ : ℝ} {K n : ℕ}
  {q : ℕ → ℝ × Tag} {κ : Type*} {J : κ → ℕ → Set ℤ}

/-- From the layer c to the layer d the path p is in the tube J. -/
def Inside (a s : ℝ) (J : ℕ → Set ℤ) (K : ℕ) (p : History) (c d : Layer) : Prop :=
  ∀ b, IsLayer none b → c ≤ b → b ≤ d →
    ∀ m < K, before (a+m*s) ≤ b → b ≤ before (a+m*s+s) → p.site b ∈ J m

theorem Inside.mono {J : ℕ → Set ℤ} {c d c' d' : Layer} (h : Inside a s J K p c d)
    (hc : c ≤ c') (hd : d' ≤ d) : Inside a s J K p c' d' :=
  fun b hb h₁ h₂ => h b hb (hc.trans h₁) (h₂.trans hd)

theorem Inside.along {J : ℕ → Set ℤ} {c d : Layer} (h : Inside a s J K p c d)
    (cut : Cutting Y) (hp : p.Valid Y none) (hc : IsLayer none c) (hd : IsLayer none d)
    (hw : p.Within c d) : Along a s J K (p.restrict c d) := by
  have hs := (cut.1 p none hp c d hc hd hw).2
  intro m hm b hb h₁ h₂
  have hb₁ : c ≤ b := hb.2.1
  have hb₂ : b ≤ d := hb.2.2
  rw [hs b ⟨hb₁,hb₂⟩]
  exact h b hb.1 hb₁ hb₂ m hm h₁ h₂

/-- The part from the launch i through the launch j is near one of the lines. -/
def OneLine (a s : ℝ) (J : κ → ℕ → Set ℤ) (K : ℕ) (p : History) (q : ℕ → ℝ × Tag)
    (i j : ℕ) : Prop :=
  ∃ l, Inside a s (J l) K p (before (q i).1) (after (q j).1)

theorem OneLine.mono (hq : Listed N p n q) {i j i' j' : ℕ} (h : OneLine a s J K p q i j)
    (hi : i ≤ i') (hi' : i' ≤ n) (hj : j' ≤ j) (hj' : j ≤ n) : OneLine a s J K p q i' j' := by
  obtain ⟨l,hl⟩ := h
  refine ⟨l,hl.mono (Interior.cyl_before (hq.le hi hi')) ?_⟩
  exact Interior.cyl_after (hq.le hj hj')

/-- Where a group cannot be continued, the path is outside the tube of the group at a
layer before the group, from the launch k on. -/
theorem OneLine.leaves {k j : ℕ}
    (h : OneLine a s J K p q (k+1) j) (hn : ¬ OneLine a s J K p q k j) :
    ∃ l, Inside a s (J l) K p (before (q (k+1)).1) (after (q j).1) ∧
      ∃ b, IsLayer none b ∧ before (q k).1 ≤ b ∧ b ≤ before (q (k+1)).1 ∧
        ∃ m < K, before (a+m*s) ≤ b ∧ b ≤ before (a+m*s+s) ∧ p.site b ∉ J l m := by
  obtain ⟨l,hl⟩ := h
  refine ⟨l,hl,?_⟩
  by_contra! hh
  refine hn ⟨l,fun b hb h₁ h₂ m hm h₃ h₄ => ?_⟩
  rcases le_total b (before (q (k+1)).1) with hb' | hb'
  · exact hh b hb h₁ hb' m hm h₃ h₄
  · exact hl b hb hb' h₂ m hm h₃ h₄

/-- A cheap path that uses an added launch has all its used launches near one line, and
all the parts between are cheap. The hypotheses are the bound of a group, that each used
launch is near a line, and that a part which leaves a tube is dear. -/
theorem cheap_one_line (h : Listed N p n q) (cut : Cutting Y) (hp : p.Valid Y none)
    (m : ℕ → ℕ) {A M O W : ℝ} (hM : A ≤ M)
    (low : ∀ i j, i ≤ j → j ≤ n → OneLine a s J K p q i j → -A ≤ part p v σ q m i j)
    (single : ∀ i ≤ n, OneLine a s J K p q i i)
    (dear : ∀ k < n, ∀ l, p.site (before (q (k+1)).1) ∈ J l (m (k+1)) →
      (∃ b, IsLayer none b ∧ before (q k).1 ≤ b ∧ b ≤ before (q (k+1)).1 ∧
        ∃ m' < K, before (a+m'*s) ≤ b ∧ b ≤ before (a+m'*s+s) ∧ p.site b ∉ J l m') →
      M ≤ rest p v σ q m k)
    (hm : ∀ i ≤ n, m i < K ∧ a+m i*s ≤ (q i).1 ∧ (q i).1 ≤ a+m i*s+s)
    (h₀ : -O ≤ (p.restrict p.first (before (q 0).1)).cost v+σ*m 0)
    (h₁ : -O ≤ (p.restrict (after (q n).1) p.last).cost v+σ*((K:ℝ)-m n-1))
    (hW : p.cost v+σ*K ≤ W) (hd : W+2*O+2*A < M) :
    OneLine a s J K p q 0 n ∧ (∀ k < n, rest p v σ q m k ≤ W+2*O+2*A) ∧
      (p.restrict p.first (before (q 0).1)).cost v+σ*m 0 ≤ W+O+A ∧
      (p.restrict (after (q n).1) p.last).cost v+σ*((K:ℝ)-m n-1) ≤ W+O+A := by
  have hs := h.split (σ := σ) (v := v) cut hp m
  rw [h.whole cut hp m K] at hW
  have hdear : ∀ k j, k < j → j ≤ n → OneLine a s J K p q (k+1) j →
      ¬ OneLine a s J K p q k j → M ≤ rest p v σ q m k := by
    intro k j hk hj h₂ h₃
    obtain ⟨l,hl,hb⟩ := OneLine.leaves h₂ h₃
    obtain ⟨hm₁,hm₂,hm₃⟩ := hm (k+1) (hk.trans_le hj)
    refine dear k (hk.trans_le hj) l (hl _ (.inl rfl) le_rfl ?_ _ hm₁
      (Interior.cyl_before hm₂) (Interior.cyl_before hm₃)) hb
    exact (Interior.cyl_before (h.le hk hj)).trans (splice_before_lt_after _).le
  have ho := one_of_cheap hM hs low single hdear h₀ h₁ hW hd
  exact ⟨ho,gaps_cheap hs low (fun i j hij hj h₂ => h₂.mono h i.zero_le (hij.trans hj) hj le_rfl)
    ho h₀ h₁ hW⟩

end TetrominoDeposition.Shells.Lines
