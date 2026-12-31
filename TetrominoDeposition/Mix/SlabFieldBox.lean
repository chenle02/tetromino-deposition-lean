/-
Le Chen. Helper 2 of `Mix/SlabToolsTarget.lean`: the counts of the marked
clocks in a box are read back from the sticky increments there. The converse of `box_local`.
-/
module

public import TetrominoDeposition.Mix.SlabToolsTarget

@[expose] public section
noncomputable section

open MeasureTheory Function Set
open scoped NNReal

namespace TetrominoDeposition.Mix

open Graphical (Time)
open Ages (Diagram)
open Cell (ClockField Observation Tag clocksOf region field_paths)
open Cell.SpatialTest Cell.BoxRedraw

variable {S : Type*} [MeasurableSpace S] (X : Diagram S)

/-- The sticky time of a physical time. -/
def sticky (u : Time) : Time := ⟨(X.α:ℝ) * u,mul_nonneg X.pos.le u.2⟩

lemma sticky_mono : Monotone (sticky X) := fun _ _ h =>
  NNReal.coe_le_coe.1 (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.2 h) X.pos.le)

lemma physical_sticky (u : Time) : X.physical (sticky X u) = u := by
  apply NNReal.coe_injective
  change ((((X.α:ℝ) * u) / X.α).toNNReal : ℝ) = u
  rw [mul_div_cancel_left₀ _ X.pos.ne', Real.toNNReal_coe]

lemma sticky_physical (s : Time) : sticky X (X.physical s) = s := by
  apply NNReal.coe_injective
  have h : ((X.physical s : Time) : ℝ) = s / X.α :=
    Real.coe_toNNReal _ (div_nonneg s.coe_nonneg X.pos.le)
  change (X.α:ℝ) * ((X.physical s : Time) : ℝ) = s
  rw [h, mul_div_cancel₀ _ X.pos.ne']

/-- The count of one stream between two physical times, from the sticky increments. -/
def countBack (e : Bool) (u v : Time) (g h : ℕ × ℝ) : ℕ :=
  if e then h.1 - g.1 else
    ⌊(h.2 - g.2 + X.drift * ((sticky X v : ℝ) - sticky X u)) / X.d + 1/2⌋₊

open scoped Classical in
/-- The counts in the box from the sticky increments. -/
def boxBack (Z : Set ℤ) (a b : Time) (g : Z → Time → ℕ × ℝ) (o : Observation) : ℕ :=
  if h : o.1.1 ∈ Z ∧ a ≤ o.2.1 ∧ o.2.1 ≤ o.2.2 ∧ o.2.2 ≤ b then
    countBack X o.1.2 o.2.1 o.2.2 (g ⟨o.1.1,h.1⟩ (sticky X o.2.1))
      (g ⟨o.1.1,h.1⟩ (sticky X o.2.2)) else 0

lemma boxBack_meas (Z : Set ℤ) (a b : Time) : Measurable (boxBack X Z a b) := by
  refine Measurable.of_eval fun o => ?_
  unfold boxBack
  split_ifs with h
  · have m (t : Time) : Measurable fun g : Z → Time → ℕ × ℝ => g ⟨o.1.1,h.1⟩ t :=
      (measurable_pi_apply t).comp (measurable_pi_apply _)
    unfold countBack
    split_ifs
    · exact (m _).fst.sub (m _).fst
    · exact Nat.measurable_floor.comp
        (((((m _).snd.sub (m _).snd).add_const _).div_const _).add_const _)
  · exact measurable_const

/-- Outside the box a region shows nothing. -/
lemma region_zero {Z : Set ℤ} {a b u v : Time} {p : Tag} (x : ClockField)
    (h : ¬ (p.1 ∈ Z ∧ a ≤ u ∧ u ≤ v ∧ v ≤ b)) : region (strip Z a b) x (p,u,v) = 0 := by
  unfold region
  dsimp only
  split_ifs with hc
  · obtain ⟨huv,hs⟩ := hc
    rcases huv.eq_or_lt with rfl | hlt
    · exact Nat.sub_self _
    · have hv := hs ⟨hlt,le_rfl⟩
      refine absurd ⟨hv.1,?_,huv,hv.2.2⟩ h
      by_contra hau
      obtain ⟨w,h1,h2⟩ := exists_between (lt_min (not_le.1 hau) hlt)
      exact absurd (hs ⟨h1,h2.le.trans (min_le_right _ _)⟩).2.1
        (not_lt.2 (h2.le.trans (min_le_left _ _)))
  · rfl

lemma clamp_id {s t u : Time} (h1 : s ≤ u) (h2 : u ≤ t) : clampTime s t u = u := by
  rw [clampTime, max_eq_right h1, min_eq_left h2]

/-- On good paths the counts of the box are read back. -/
lemma boxBack_field {Z : Set ℤ} {s t : Time} {x : ClockField}
    (hx : ∀ p, x p 0 = 0 ∧ Monotone (x p)) :
    boxBack X Z (X.physical s) (X.physical t) (boxInput (fieldE X) (fieldS X) Z s t x) =
      region (strip Z (X.physical s) (X.physical t)) x := by
  funext o
  obtain ⟨p,u,v⟩ := o
  unfold boxBack
  split_ifs with h
  · obtain ⟨hz,hu,huv,hv⟩ := h
    dsimp only at hz hu huv hv ⊢
    rw [region_strip hz x hu huv hv]
    have k1 : s ≤ sticky X u := (sticky_physical X s).symm.le.trans (sticky_mono X hu)
    have k2 : sticky X v ≤ t := (sticky_mono X hv).trans (sticky_physical X t).le
    have k3 := sticky_mono X huv
    unfold countBack boxInput fieldE fieldS
    dsimp only
    rw [clamp_id k1 (k3.trans k2), clamp_id (k1.trans k3) k2, physical_sticky, physical_sticky]
    obtain ⟨z,e⟩ := p
    have m1 := (hx (z,e)).2 hu
    have m2 := (hx (z,e)).2 huv
    cases e with
    | true =>
      simp only [ite_true]
      omega
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      have hd := X.d_pos.ne'
      have e1 : (X.d * (x (z,false) v:ℝ) - X.drift * (sticky X v:ℝ) -
          (X.d * (x (z,false) (X.physical s):ℝ) - X.drift * (s:ℝ)) -
          (X.d * (x (z,false) u:ℝ) - X.drift * (sticky X u:ℝ) -
          (X.d * (x (z,false) (X.physical s):ℝ) - X.drift * (s:ℝ))) +
          X.drift * ((sticky X v:ℝ) - sticky X u)) / X.d =
          ((x (z,false) v - x (z,false) u : ℕ):ℝ) := by
        rw [Nat.cast_sub m2, div_eq_iff hd]
        ring
      rw [e1, Nat.floor_eq_iff (by positivity)]
      constructor <;> linarith
  · exact (region_zero x h).symm

theorem slabFieldBox.{v} : FieldBox.{v} := by
  intro S _ X Z s t _ G hG
  obtain ⟨D,hD,rfl⟩ := hG
  refine ⟨boxBack X Z (X.physical s) (X.physical t) ⁻¹' D,boxBack_meas X Z _ _ hD,?_⟩
  filter_upwards [field_paths X.clocks] with ω hω
  have e := boxBack_field X (Z := Z) (s := s) (t := t) hω
  change boxBack X Z _ _ (boxInput (fieldE X) (fieldS X) Z s t (clocksOf X.N X.B ω)) ∈ D ↔ _
  rw [e]
  rfl

end TetrominoDeposition.Mix
