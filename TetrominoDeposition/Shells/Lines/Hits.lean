/-
Le Chen. The used launches of a path in order, and its cost cut there. The panels of the
groups and of the parts between them add up exactly. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Lines.Clusters
public import TetrominoDeposition.Shells.Lines.Groups

@[expose] public section
noncomputable section

open Function Set

namespace TetrominoDeposition.Shells.Lines

open Cell (AxisZ Tag)
open Diameter (splice_before_lt_after splice_cost_split)

variable {X Y : AxisZ} {N : Set (ℝ × Tag)} {p : History} {v σ : ℝ}

/-- The launches q 0, …, q n are those which p uses among N, in order of time. -/
structure Listed (N : Set (ℝ × Tag)) (p : History) (n : ℕ) (q : ℕ → ℝ × Tag) : Prop where
  hit : ∀ i ≤ n, Hit N p (q i)
  lt : ∀ i j, i < j → j ≤ n → (q i).1 < (q j).1
  all : ∀ w, Hit N p w → ∃ i ≤ n, w = q i

theorem More.listed (h : More X Y N) {w : ℝ × Tag} (hw : Hit N p w) :
    ∃ n q, Listed N p n q := by
  classical
  let T := (h.finite.toFinset.filter (Hit N p)).image Prod.fst
  have hT (t : ℝ) : t ∈ T ↔ ∃ z, Hit N p (t,z) := by
    simp only [T,Finset.mem_image,Finset.mem_filter,Set.Finite.mem_toFinset]
    constructor
    · rintro ⟨q,⟨-,hq⟩,rfl⟩
      exact ⟨q.2,hq⟩
    · rintro ⟨z,hz⟩
      exact ⟨(t,z),⟨hz.1,hz⟩,rfl⟩
  have hpos : 0 < T.card := Finset.card_pos.mpr ⟨w.1,(hT _).mpr ⟨w.2,hw⟩⟩
  let e := T.orderEmbOfFin rfl
  choose g hg using fun i : Fin T.card => (hT _).mp (T.orderEmbOfFin_mem rfl i)
  let q : ℕ → ℝ × Tag := fun i => if hi : i < T.card then (e ⟨i,hi⟩,g ⟨i,hi⟩) else w
  have hq (i : ℕ) (hi : i < T.card) : q i = (e ⟨i,hi⟩,g ⟨i,hi⟩) := dite_eq_left hi
  refine ⟨T.card-1,q,fun i hi => ?_,fun i j hij hj => ?_,fun u hu => ?_⟩
  · rw [hq i (by omega)]
    exact hg _
  · rw [hq i (by omega),hq j (by omega)]
    exact e.strictMono hij
  · have hm : u.1 ∈ T := (hT _).mpr ⟨u.2,hu⟩
    obtain ⟨⟨i,hi⟩,hi'⟩ : u.1 ∈ Set.range e := by
      rw [T.range_orderEmbOfFin rfl]; exact hm
    refine ⟨i,by omega,?_⟩
    rw [hq i hi]
    exact h.eq_of_time hu.1 (hg ⟨i,hi⟩).1 hi'.symm

namespace Listed

variable {n : ℕ} {q : ℕ → ℝ × Tag}

theorem le (h : Listed N p n q) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ n) : (q i).1 ≤ (q j).1 := by
  rcases hij.eq_or_lt with rfl | hij
  · exact le_rfl
  · exact (h.lt i j hij hj).le

/-- Between two successive ones nothing is used. -/
theorem unused (h : Listed N p n q) {k : ℕ} (hk : k < n) :
    Unused N p (after (q k).1) (before (q (k+1)).1) := by
  intro w hw h₁ h₂ h₃
  have f₁ := (h.hit k hk.le).2.1
  have f₂ := (h.hit (k+1) hk).2.2.1
  obtain ⟨i,hi,rfl⟩ := h.all w ⟨hw,(f₁.trans (splice_before_lt_after _).le).trans h₁,
    (h₂.trans (splice_before_lt_after _).le).trans f₂,h₃⟩
  have g₁ := lt_of_after_le h₁
  have g₂ := lt_of_after_le h₂
  rcases Nat.lt_or_ge k i with hik | hik
  · exact g₂.not_ge (h.le hik hi)
  · exact g₁.not_ge (h.le hik hk.le)

theorem unused_first (h : Listed N p n q) : Unused N p p.first (before (q 0).1) := by
  intro w hw h₁ h₂ h₃
  have f₂ := (h.hit 0 n.zero_le).2.2.1
  obtain ⟨i,hi,rfl⟩ := h.all w ⟨hw,h₁,(h₂.trans (splice_before_lt_after _).le).trans f₂,h₃⟩
  exact (lt_of_after_le h₂).not_ge (h.le i.zero_le hi)

theorem unused_last (h : Listed N p n q) : Unused N p (after (q n).1) p.last := by
  intro w hw h₁ h₂ h₃
  have f₁ := (h.hit n le_rfl).2.1
  obtain ⟨i,hi,rfl⟩ := h.all w ⟨hw,(f₁.trans (splice_before_lt_after _).le).trans h₁,h₂,h₃⟩
  exact (lt_of_after_le h₁).not_ge (h.le hi le_rfl)

end Listed

/-- The cost from the launch i through the launch j, plus σ for each of the panels m i to
m j. -/
def part (p : History) (v σ : ℝ) (q : ℕ → ℝ × Tag) (m : ℕ → ℕ) (i j : ℕ) : ℝ :=
  (p.restrict (before (q i).1) (after (q j).1)).cost v+σ*((m j:ℝ)-m i+1)

/-- The cost between the launches k and k+1, plus σ for each panel between. This number of
panels is -1 when both are in one panel. -/
def rest (p : History) (v σ : ℝ) (q : ℕ → ℝ × Tag) (m : ℕ → ℕ) (k : ℕ) : ℝ :=
  (p.restrict (after (q k).1) (before (q (k+1)).1)).cost v+σ*((m (k+1):ℝ)-m k-1)

theorem Listed.split (h : Listed N p n q) (cut : Cutting Y) (hp : p.Valid Y none)
    (m : ℕ → ℕ) (i k j : ℕ) (hik : i ≤ k) (hkj : k < j) (hj : j ≤ n) :
    part p v σ q m i j = part p v σ q m i k+rest p v σ q m k+part p v σ q m (k+1) j := by
  have f₁ := (h.hit i (hik.trans (hkj.le.trans hj))).2.1
  have f₂ := (h.hit j hj).2.2.1
  have g₁ : before (q i).1 ≤ after (q k).1 :=
    (Interior.cyl_before (h.le hik (hkj.le.trans hj))).trans (splice_before_lt_after _).le
  have g₂ : after (q k).1 ≤ before (q (k+1)).1 :=
    after_le_before (h.lt k (k+1) k.lt_succ_self (hkj.trans_le hj))
  have g₃ : before (q (k+1)).1 ≤ after (q j).1 :=
    (Interior.cyl_before (h.le hkj hj)).trans (splice_before_lt_after _).le
  have l₁ : IsLayer none (before (q i).1) := .inl rfl
  have l₂ : IsLayer none (after (q k).1) := .inr (.inl rfl)
  have l₃ : IsLayer none (before (q (k+1)).1) := .inl rfl
  have l₄ : IsLayer none (after (q j).1) := .inr (.inl rfl)
  have e₁ := splice_cost_split cut hp l₁ l₂ l₄ ⟨f₁,g₁.trans (g₂.trans g₃),f₂⟩ g₁
    (g₂.trans g₃) v
  have e₂ := splice_cost_split cut hp l₂ l₃ l₄ ⟨f₁.trans g₁,g₂.trans g₃,f₂⟩ g₂ g₃ v
  unfold part rest
  rw [e₁,e₂]
  ring

/-- The whole cost, with σ K for all panels: the outside parts take the panels before the
first and after the last used launch. -/
theorem Listed.whole (h : Listed N p n q) (cut : Cutting Y) (hp : p.Valid Y none)
    (m : ℕ → ℕ) (K : ℕ) :
    p.cost v+σ*K = ((p.restrict p.first (before (q 0).1)).cost v+σ*m 0)+
      part p v σ q m 0 n+((p.restrict (after (q n).1) p.last).cost v+σ*((K:ℝ)-m n-1)) := by
  have f₁ := (h.hit 0 n.zero_le).2.1
  have f₂ := (h.hit n le_rfl).2.2.1
  have g : before (q 0).1 ≤ after (q n).1 :=
    (Interior.cyl_before (h.le n.zero_le le_rfl)).trans (splice_before_lt_after _).le
  have := Diameter.splice_cost cut hp (.inl rfl) (.inr (.inl rfl)) ⟨f₁,g,f₂⟩ v
  unfold part
  rw [this]
  ring

end TetrominoDeposition.Shells.Lines
