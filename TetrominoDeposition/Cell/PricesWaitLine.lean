/-
Le Chen. The wait count, last part (1): the tie before a short wait, on the line. A tie seen
in infinitely many boxes is a tie of the line. Book, Chapter 15 (E:fixed-necessary).
-/
module

public import TetrominoDeposition.Cell.IncrementPricesShort
public import TetrominoDeposition.Cell.FieldContact
public import TetrominoDeposition.Cell.IncrementWinner
public import TetrominoDeposition.Cell.DropLetters

@[expose] public section
noncomputable section

open Function Set Filter MeasureTheory

namespace TetrominoDeposition.Cell

open Graphical

namespace Competition

open scoped Classical

variable {n : Counts} {B : Bits} {x : ClockField} {s t Δ : Time} {Λ Γ : Finset ℤ} {y a : ℤ}

lemma listed.sub {J K : List SKey} (h : listed x Λ t J) (h' : listed x Γ t K) (hg : Λ ⊆ Γ) :
    (sletters J).Sublist (sletters K) := by
  let f := fun w : SKey => decide (w.1.1 ∈ Λ)
  have e : listed x Λ t (K.filter f) := by
    refine ⟨fun w => ?_,h'.2.filter f⟩
    rw [List.mem_filter, h'.1, decide_eq_true_eq]
    exact ⟨fun g => ⟨g.2,g.1.2⟩,fun g => ⟨⟨hg g.1,g.2⟩,g.1⟩⟩
  rw [h.unique e]
  exact List.filter_sublist.map _

/-- The remaining scores of the boxes of the wait count. -/
lemma box_rest (hn : good n) (B : Bits) (s : Time) (j : ℤ) :
    ∀ᶠ q : ℕ in atTop, ∀ V, listed (fieldOf n B) (Finset.Icc (-q : ℤ) q) s V →
      ((sletters V).foldr readRow flat) j = IncrementSupply.rest n (marks B) s j := by
  have h₁ := field_rest hn B s j
  filter_upwards [h₁,(tendsto_sub_atTop_nat 1).eventually h₁,eventually_ge_atTop 1]
    with q ⟨V₁,hV₁,e₁⟩ ⟨V₂,hV₂,e₂⟩ hq V hV
  refine le_antisymm ?_ ?_
  · rw [← e₁]
    refine subword_row (hV.sub hV₁ fun i hi => ?_) flat j
    rw [Finset.mem_Icc] at hi
    exact Finset.mem_Ico.2 (by omega)
  · rw [← e₂]
    refine subword_row (hV₂.sub hV fun i hi => ?_) flat j
    rw [Finset.mem_Ico] at hi
    exact Finset.mem_Icc.2 (by omega)

/-- E:fixed-necessary with D_r(Δ) on the line, at the physical time s. -/
def lineTie (n : Counts) (B : Bits) (t s : Time) (y a : ℤ) (Δ : Time) : Prop :=
  let k := IncrementSupply.cut n (marks B) t s y a
  (∃ c : ℝ, IncrementSupply.joint n (marks B) t s y a k = (c : WithBot ℝ) ∧
    IncrementSupply.joint n (marks B) t s y a (k+1) = (c : WithBot ℝ) ∧
    IncrementSupply.best n (marks B) t y a =
      c + max (IncrementSupply.rest n (marks B) s k) (IncrementSupply.rest n (marks B) s (k+1))) ∧
  ∃ w : Tag, (w.1 = k ∨ w.1 = k+1 ∨ w.1 = k+2) ∧ fieldOf n B w (s-Δ) < fieldOf n B w s

theorem wait_line (hn : good n) (hst : s ≤ t) (hy : 1 ≤ y)
    (h : ∃ᶠ q : ℕ in atTop, waitTie (Finset.Icc (-q : ℤ) q) y a Δ t (fieldOf n B) s) :
    lineTie n B t s y a Δ := by
  obtain ⟨k,hk⟩ : ∃ k, k = IncrementSupply.cut n (marks B) t s y a := ⟨_,rfl⟩
  have hb := Competition.joint_best hn hst (marks B) y a
  obtain ⟨j₀,hj₀⟩ := hb.1
  beta_reduce at hj₀
  obtain ⟨q,⟨p,hs,hnear,w,hw,hsite,htime⟩,⟨p',hp',hj,hc⟩,h₀,h₁,h₂⟩ :=
    (h.and_eventually ((field_race hn hst B y hy a).and ((box_rest hn B s j₀).and
      ((box_rest hn B s k).and (box_rest hn B s (k+1)))))).exists
  have eΛ : Finset.Ico (-q : ℤ) (q+1) = Finset.Icc (-q : ℤ) q := by
    ext i; rw [Finset.mem_Ico, Finset.mem_Icc]; omega
  rw [eΛ] at hp'
  have hreg : ∀ e : Bool, regular (fun i => fieldOf n B (i,e)) := fun e =>
    ((decomposition n hn.1 B).2 e).1
  -- the two splits agree
  have ep : p = p' := by
    have e := hs.1.unique hp'.1
    have f : p.1 = p'.1 := by
      have g₁ : (p.1 ++ p.2).filter (fun w => decide (s < tstamp (fieldOf n B) t w)) = p.1 := by
        rw [List.filter_append, List.filter_eq_self.2 fun w hw => decide_eq_true (hs.2.1 w hw),
          List.filter_eq_nil_iff.2 fun w hw => by simpa using (hs.2.2 w hw).le, List.append_nil]
      have g₂ : (p'.1 ++ p'.2).filter (fun w => decide (s < tstamp (fieldOf n B) t w)) = p'.1 := by
        rw [List.filter_append, List.filter_eq_self.2 fun w hw => decide_eq_true (hp'.2.1 w hw),
          List.filter_eq_nil_iff.2 fun w hw => by simpa using hp'.2.2 w hw, List.append_nil]
      rw [← g₁, ← g₂, e]
    refine Prod.ext f ?_
    rw [f] at e
    exact List.append_cancel_left e
  subst ep
  have hw' := (hs.1.1 w).1 (List.mem_append_right _ hw)
  have hpt := fun v => point_le_iff (t := v) (hreg w.1.2) hw'.2
  -- the launches up to s, listed at the time s
  have hV : ∃ V, listed (fieldOf n B) (Finset.Icc (-q : ℤ) q) s V ∧ sletters V = sletters p.2 := by
    obtain ⟨J,hJ,_⟩ := schedule_exists hn.1 s t (Finset.Icc (-q : ℤ) q)
    obtain ⟨K,hK,hf⟩ := fsplit_of_schedule hn.1 hst B hJ
    refine ⟨_,listed_of_schedule hn.1 B hK,?_⟩
    rw [sletters_key, ← hf.unique hp', sletters_key]
  obtain ⟨V,hV,eV⟩ := hV
  have hflat : (fun j : ℤ => 0*(j:ℝ)) = flat := by funext j; simp [flat]
  obtain ⟨c,hc₀,hc₁,hv⟩ := hnear
  rw [hflat, ← eV] at hv
  have hcut : (ordinaryRun y ((a:ℝ) - 0*y) (sletters p.1)).cut = k := by rw [hk, ← hc]; rfl
  rw [hcut, hj] at hc₀ hc₁ hv
  rw [h₁ V hV, h₂ V hV] at hv
  refine ⟨⟨c,by rw [← hk]; exact hc₀,by rw [← hk]; exact hc₁,?_⟩,
    w.1,by rw [← hk, ← hcut]; exact hsite,?_⟩
  · rw [← hk]
    refine le_antisymm ?_ ?_
    · have g := evaluates_le hv j₀
      rw [h₀ V hV, hj₀] at g
      exact WithBot.coe_le_coe.1 g
    · have g₀ := evaluates_le hb k
      have g₁ := evaluates_le hb (k+1)
      rw [hc₀, ← WithBot.coe_add, WithBot.coe_le_coe] at g₀
      rw [hc₁, ← WithBot.coe_add, WithBot.coe_le_coe] at g₁
      rw [← max_add_add_left]
      exact max_le g₀ g₁
  · refine lt_of_le_of_lt (not_lt.1 fun g => ?_) ((hpt s).1 (hs.2.2 w hw).le)
    exact absurd htime (not_lt.2 ((hpt (s-Δ)).2 g))

end Competition

end TetrominoDeposition.Cell
