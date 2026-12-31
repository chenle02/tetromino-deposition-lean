/- Le Chen. The centered terminal row seen from an arbitrary site and all reverse weights on a
full label-level array. -/
module

public import TetrominoDeposition.Goe.GeoLayer.Closure
public import Mathlib.MeasureTheory.Function.Floor

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Measure
open TetrominoDeposition.Goe.ExpLayer

namespace TetrominoDeposition.Goe.Geo.Reverse

abbrev Tape := ℤ ⊕ ℕ × ℤ → ℝ

/-- Fit the used layers into a two-sided array. Fill all other levels from unused layers. -/
def code (L : ℕ) (k : ℤ) : ℕ :=
  if k < 0 then 2 * ((-k).toNat + L) + 1 else
  if k < L then k.toNat else 2 * k.toNat

lemma code_inj (L : ℕ) : Function.Injective (code L) := by
  intro i j h
  unfold code at h
  split_ifs at h <;> omega

def addr (L : ℕ) (p : ℤ × ℤ) : ℤ × ℤ := (p.1, (code L p.2 : ℤ) + 1)

lemma addr_inj (L : ℕ) : Function.Injective (addr L) := by
  rintro ⟨i,k⟩ ⟨j,l⟩ e
  simp [addr] at e
  exact Prod.ext e.1 (code_inj L e.2)

def reverseWeights (L : ℕ) (t : Tape) : Weights :=
  fun p => ⌊t (.inr (code L p.2, -p.1))⌋₊

lemma reverse_meas (L : ℕ) : Measurable (reverseWeights L) := by
  exact measurable_pi_iff.mpr fun p => (measurable_pi_apply (Sum.inr (code L p.2, -p.1))).nat_floor

def view (s : ℤ) (t : Tape) : ℤ → ℝ := fun i =>
  (∑ j ∈ Finset.Ico s (s+i), t (.inl j)) - ∑ j ∈ Finset.Ico (s+i) s, t (.inl j)

lemma view_meas (s : ℤ) : Measurable (view s) := by
  unfold view
  fun_prop

private lemma telescope (f : ℤ → ℝ) {i j : ℤ} (h : i ≤ j) :
    ∑ k ∈ Finset.Ico i j, (f (k+1) - f k) = f j - f i := by
  induction j, h using Int.leInduction with
  | base => simp
  | succ j hj ih =>
    have he : Finset.Ico i (j+1) = insert j (Finset.Ico i j) := by
      ext b
      simp only [Finset.mem_insert, Finset.mem_Ico]
      omega
    rw [he, Finset.sum_insert (by simp), ih]
    ring

lemma view_eq (s : ℤ) (W : ℤ → ℝ) (η : ℕ → ℤ → ℝ) (L : ℕ) :
    view s (state W η L) = fun i => rows W η L (s+i) - rows W η L s := by
  funext i
  unfold view
  simp only [state, Sum.elim_inl, ExpLayer.diff]
  rcases le_total s (s+i) with h|h
  · rw [Finset.Ico_eq_empty_of_le h, Finset.sum_empty, sub_zero]
    exact telescope _ h
  · rw [Finset.Ico_eq_empty_of_le h, Finset.sum_empty, zero_sub, telescope _ h, neg_sub]

def shift (s : ℤ) (k : ℤ ⊕ ℕ × ℤ) : ℤ ⊕ ℕ × ℤ :=
  Sum.map (fun i => s+i) id k

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {a b : ℝ} {W : Ω → ℤ → ℝ} {η : Ω → ℕ → ℤ → ℝ}

lemma shifted (hr : EdgeRatios a b) (h : GeoStart P a b W η) (L : ℕ) (s : ℤ) :
    IdentDistrib (fun ω => state (W ω) (η ω) L ∘ shift s)
      (fun ω => state (W ω) (η ω) 0) P P := by
  have := Layer.stateLaw_probability hr
  have hs : Function.Injective (shift s) :=
    (show Function.Injective (fun i : ℤ => s+i) from fun _ _ e => add_left_cancel e).sumMap
      Function.injective_id
  have hd := law_precomp (Layer.state_law hr h L) hs
  have hm : (fun k => Layer.stateLaw a b (shift s k)) = Layer.stateLaw a b := by
    funext k; cases k <;> rfl
  rw [hm] at hd
  exact hd.identDistrib (Layer.state_start hr h)

lemma view_shift (s : ℤ) (W : ℤ → ℝ) (η : ℕ → ℤ → ℝ) (L : ℕ) :
    view 0 (state W η L ∘ shift s) = fun i => rows W η L (s+i) - rows W η L s := by
  let W' := fun i => rows W η L (s+i)
  have h : view 0 (state W η L ∘ shift s) = view 0 (state W' η 0) := by
    funext i
    simp only [view, Function.comp_apply, shift, Sum.map_inl, state, Sum.elim_inl,
      rows, ExpLayer.diff, W', add_assoc]
  rw [h, view_eq]
  simp [W', rows]

lemma reverse_integral (hr : EdgeRatios a b) (h : GeoStart P a b W η) (L : ℕ) :
    ∀ᵐ ω ∂P, ∀ k < L, ∀ j : ℤ,
      (reverseWeights L (state (W ω) (η ω) L) (j,k) : ℝ) = backs (W ω) (η ω) k (-j) := by
  refine ae_all_iff.mpr fun k => ae_all_iff.mpr fun hk => ae_all_iff.mpr fun j => ?_
  have hl := (geoReverseArray _ _ hr _ _ W η h L).2.1 ⟨k,hk⟩ (-j)
  have hm : MeasurableSet {r : ℝ | (⌊r⌋₊ : ℝ) = r} :=
    measurableSet_eq_fun (measurable_of_countable (fun n : ℕ => (n : ℝ)) |>.comp
      (measurable_id (α := ℝ)).nat_floor) measurable_id
  have hp : ∀ᵐ r ∂geoLaw (1/2), (⌊r⌋₊ : ℝ) = r := by
    rw [← geoLaw_half]
    refine (ae_map_iff (measurable_of_countable _).aemeasurable hm).mpr ?_
    exact .of_forall fun i => by simp
  have hq := (hl.ae_iff (p := fun r => (⌊r⌋₊ : ℝ) = r)
    (measurableSet_setOfPred.mp hm)).mpr hp
  have hc : code L k = k := by unfold code; split_ifs <;> omega
  simpa only [reverseWeights, hc, state, Sum.elim_inr, ite_eq_left hk] using hq

end TetrominoDeposition.Goe.Geo.Reverse
