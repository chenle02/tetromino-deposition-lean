/-
Le Chen. I10i V.2. Observing all panel fronts on regular axes. Book, Chapters 16 and 20.
Adapts Shells.Selected.InspectFront to the bar.
-/
module

public import TetrominoDeposition.Sh.UprightMeet.InspectLabel
public import TetrominoDeposition.Shells.Selected.TraceStrip
public import TetrominoDeposition.Shells.Selected.Miss
public import TetrominoDeposition.Shells.CuttingPlanarity.Cutting

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set

namespace TetrominoDeposition.Sh.Upright.Trace.Meet

open Cell (AxisZ)
open Shells
open Diameter (Visible slab_on layer_const)
open Selected (front before_mono after_mono trace_inside inner_band)

/-- The observed restriction determines all labels. No hypothesis of
finite search, or any choice of a law on axes, enters the reader. -/
lemma observed_front {T a r : ℝ} {n m : ℕ} (ha : 0 ≤ a) (hr : 0 < r)
    (hu : a+n*r ≤ T) (site : Fin m → ℤ) (offer : Fin m → ℝ) (right : Bool) :
    ∃ A : (Fin n → ℤ) → Set AxisZ,
      (∀ b, Observed T a (n*r) site offer right (A b)) ∧
      Pairwise (fun i j => Disjoint (A i) (A j)) ∧
      ∀ X, RegularAxis X → ∀ q, Chosen T site offer right X q →
        X ∈ A (fun i : Fin n => q.site (front a r i)) := by
  let label (q : History) := fun i : Fin n => q.site (front a r i)
  have h₀ := before_mono (show a ≤ a+n*r from le_add_of_nonneg_right
    (mul_nonneg (Nat.cast_nonneg _) hr.le))
  have he := h₀.trans (Diameter.splice_before_lt_after _).le
  have hi (i : Fin n) : front a r i ∈ Icc (before a) (after (a+n*r)) := by
    have hw : front a r i ≤ Diameter.meshRight a r i :=
      (Diameter.mesh_faces a hr rfl i.isLt).2.1
    exact trace_inside hr.le rfl i ⟨le_rfl,hw⟩
  have hv (p : AxisZ → History) (hp : Diameter.Observed id p) (b : Fin n → ℤ) :
      Visible id (fun X => label (p X) = b) := by
    simp only [label,funext_iff]
    exact Visible.all fun i => Visible.of_meas
      (measurableSet_eq_fun (hp.site _ (layer_const (front a r i))) measurable_const)
  have hq {X : AxisZ} {q : History} (h : Chosen T site offer right X q) (i : Fin n) :
      q.On none (front a r i) :=
    (slab_on h.1.1).mpr ⟨.inl rfl,inner_band ha hu (hi i)⟩
  obtain ⟨A,hm,hd,hb⟩ := chosen_labels (T := T) (site := site) (offer := offer)
    (right := right) label hv fun _ _ _ _ hp hk => funext fun i =>
      front_coincide hp hk _ (hq hp i)
  refine ⟨A,fun b => ⟨hm b,?_⟩,hd,fun X hX q h => (hb X hX q h _).mpr rfl⟩
  have read {X : AxisZ} {p : History} (hp : Chosen T site offer right X p) :
      label (p.restrict (before a) (after (a+n*r))) = label p := by
    have hs := hp.1.1
    have hw : p.Within (before a) (after (a+n*r)) :=
      ⟨hs.2.1.trans_le (before_mono ha),he,
        (after_mono (hu.trans_eq (zero_add T).symm)).trans_eq hs.2.2.symm⟩
    exact funext fun i =>
      ((CuttingPlanarity.cutting X).1 _ _ hs.1 _ _ (.inl rfl) (.inr (.inl rfl)) hw).2 _ (hi i)
  intro X Y hX hY p q hp hk hs
  rw [hb X hX p hp,hb Y hY q hk,← read hp,← read hk,hs.1]

end TetrominoDeposition.Sh.Upright.Trace.Meet
