/-
Le Chen. Identify the normalized middle and fresh laws from the clock split. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Endgame.TripleAssemblyTarget
public import TetrominoDeposition.Endgame.TripleOffersSecond

@[expose] public section
noncomputable section

open MeasureTheory

namespace TetrominoDeposition.Endgame

open Graphical

namespace Triple

lemma measurable_profile : Measurable profile := by
  refine measurable_pi_iff.mpr fun i => ?_
  exact (((measurable_pi_apply i).comp measurable_snd.fst).add
    ((measurable_pi_apply i).comp measurable_snd.snd.fst)).sub
    ((measurable_pi_apply 0).comp measurable_snd.snd.fst)

lemma measurable_readMiddle (r : ℕ) : Measurable (readMiddle r) := by
  refine measurable_pi_iff.mpr fun i => ?_
  have hg (j : ℤ) : Measurable (fun s : MiddleSample => s.2.2.1 j) :=
    (measurable_pi_apply j).comp measurable_snd.snd.fst
  have hx (j : ℤ) : Measurable (fun s : MiddleSample => s.2.1 j) :=
    (measurable_pi_apply j).comp measurable_snd.fst
  cases i
  · exact hg 0
  · exact hg r
  · exact hg (-(r : ℤ))
  · exact measurable_snd.snd.snd
  · exact hx r
  · exact hx (-(r : ℤ))
  · exact (measurable_snd.snd.snd.sub (hg 0)).sub
      ((Offers.measurable_best r).comp (measurable_fst.prodMk measurable_profile))

lemma measurable_readFresh (r : ℕ) : Measurable (readFresh r) := by
  refine measurable_pi_iff.mpr fun i => ?_
  cases i
  · exact measurable_snd.snd
  · exact (measurable_pi_apply (r : ℤ)).comp measurable_snd.fst
  · exact (measurable_pi_apply (-(r : ℤ))).comp measurable_snd.fst
  · exact measurable_snd.snd.sub
      ((Offers.measurable_best r).comp (measurable_fst.prodMk measurable_snd.fst))

lemma measurable_middle (B : ℝ) : Measurable (middle B) := by
  refine measurable_pi_iff.mpr fun i => ?_
  have h (j : Middle) : Measurable (fun x : Middle → ℝ => x j) := measurable_pi_apply j
  fin_cases i
  · exact (((h .gainTwo).sub (h .gainZero)).sub (h .loss)).div_const B
  · exact (((h .walkPlus).add (h .gainPlus)).sub (h .gainZero)).div_const B
  · exact (((h .walkMinus).add (h .gainMinus)).sub (h .gainZero)).div_const B

lemma measurable_fresh (B : ℝ) : Measurable (fresh B) := by
  refine measurable_pi_iff.mpr fun i => ?_
  have h (j : Fresh) : Measurable (fun x : Fresh → ℝ => x j) := measurable_pi_apply j
  fin_cases i
  · exact ((h .gain).sub (h .loss)).div_const B
  · exact (h .walkPlus).div_const B
  · exact (h .walkMinus).div_const B

/-- Subtracting the loss from the full increment recovers the restricted gain. -/
lemma middle_comp (B : ℝ) (r : ℕ) :
    middle B ∘ readMiddle r = Offers.triple B r ∘ (fun s => (s.1, profile s)) := by
  funext s
  simp only [Function.comp_apply, middle, readMiddle, Offers.triple, profile, sub_sub_cancel]

lemma fresh_comp (B : ℝ) (r : ℕ) :
    fresh B ∘ readFresh r = Offers.triple B r ∘ (fun s => (s.1, s.2.1)) := by
  funext s
  simp only [Function.comp_apply, fresh, readFresh, Offers.triple, sub_sub_cancel]

/-- The middle profile agrees at zero with the original walk. -/
lemma profile_pinned {M : Measure MiddleSample} {ρ : Measure Offers.Row}
    [IsProbabilityMeasure ρ] {μ ν : Gaussian.Law} [IsProbabilityMeasure μ]
    (hν : Offers.Pinned ν) (hx : M.map (fun s => s.2.1) = ν)
    (hm : M.map (fun s => (s.1, profile s)) = ρ.prod μ) :
    Offers.Pinned μ := by
  have hμ : M.map profile = μ := by
    calc
      M.map profile = (M.map (fun s => (s.1, profile s))).map Prod.snd := by
        rw [Measure.map_map measurable_snd (measurable_fst.prodMk measurable_profile)]
        rfl
      _ = μ := by rw [hm, Measure.map_snd_prod, measure_univ, one_smul]
  unfold Offers.Pinned at hν ⊢
  rw [← hx] at hν
  rw [← hμ, ae_map_iff measurable_profile.aemeasurable
    (measurableSet_eq_fun (measurable_pi_apply 0) measurable_const)]
  filter_upwards [ae_of_ae_map measurable_snd.fst.aemeasurable hν] with s hs
  simpa only [profile, add_sub_cancel_right] using hs

end Triple

open Triple

/-- These are joint laws of triples. No coupling between M and F is required. -/
theorem tripleIdentification : TripleIdentification := by
  intro M F _ _ ρ _ μ ν _ _ hν h
  obtain ⟨hx, hm, hf⟩ := h
  refine ⟨profile_pinned hν hx hm, fun B r => ?_⟩
  constructor
  · rw [middleLaw, ← hm, Measure.map_map (measurable_middle B) (measurable_readMiddle r),
      Measure.map_map (Offers.measurable_triple B r) (measurable_fst.prodMk measurable_profile),
      middle_comp]
  · rw [freshLaw, ← hf, Measure.map_map (measurable_fresh B) (measurable_readFresh r),
      Measure.map_map (Offers.measurable_triple B r) (measurable_fst.prodMk measurable_snd.fst),
      fresh_comp]

end TetrominoDeposition.Endgame
