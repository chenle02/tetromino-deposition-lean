/-
Le Chen. The sites at all panel fronts are observable labels. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Selected.InspectLabel
public import TetrominoDeposition.Shells.Selected.TraceStrip
public import TetrominoDeposition.Shells.Selected.Miss

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells.Selected

open Cell (AxisZ)
open Variables (Scales)
open Diameter (slab)

open Diameter (Visible slab_on layer_const)

lemma observed_front {Ω : Type*} [MeasurableSpace Ω] (D : Diameter.Data Ω) {T a r : ℝ}
    {n m : ℕ} (_hT : 0 < T) (ha : 0 ≤ a) (hr : 0 < r) (_hn : 0 < n)
    (hu : a+n*r ≤ T) (_hm : 0 < m) (site : Fin m → ℤ) (offer : Fin m → ℝ)
    (right : Bool) :
    ∃ A : (Fin n → ℤ) → Set AxisZ,
      (∀ b, Observed T a (n*r) site offer right (A b)) ∧
      Pairwise (fun i j => Disjoint (A i) (A j)) ∧
      ∀ᵐ ω ∂D.law, ∀ q, Chosen T site offer right (D.read ω) q →
        D.read ω ∈ A (fun i : Fin n => q.site (front a r i)) := by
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
    (slab_on (chosen_slab h)).mpr ⟨.inl rfl,inner_band ha hu (hi i)⟩
  obtain ⟨A,hm,hd,hb⟩ := chosen_labels (T := T) (site := site) (offer := offer)
    (right := right) label hv fun _ _ _ _ hp hk => funext fun i => chosen_sites hp hk _ (hq hp i)
  refine ⟨A,fun b => ⟨hm b,?_⟩,hd,?_⟩
  · have read {X : AxisZ} {p : History} (hX : RegularAxis X)
        (hp : Chosen T site offer right X p) :
        label (p.restrict (before a) (after (a+n*r))) = label p := by
      have hs := chosen_slab hp
      have hw : p.Within (before a) (after (a+n*r)) :=
        ⟨hs.2.1.trans_le (before_mono ha),he,
          (after_mono (hu.trans_eq (zero_add T).symm)).trans_eq hs.2.2.symm⟩
      exact funext fun i => ((D.cut X hX).1 _ _ hs.1 _ _ (.inl rfl) (.inr (.inl rfl)) hw).2 _ (hi i)
    intro X Y hX hY p q hp hk hs
    rw [hb X hX p hp,hb Y hY q hk,← read hX hp,← read hY hk,hs.1]
  · filter_upwards [D.support] with ω hω q h
    exact (hb _ hω.1 q h _).mpr rfl

end TetrominoDeposition.Shells.Selected
