/- Restrict the U3 space-time convergence to the square needed for U4(b). -/
module

public import TetrominoDeposition.Goe.CandidateTarget
public import TetrominoDeposition.Goe.StationaryBTarget

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal Topology ENNReal

namespace TetrominoDeposition.Goe

namespace StationaryB

variable {T Ω : Type} [MeasurableSpace T] [MeasurableSpace Ω]
  {μ : Measure T} [IsProbabilityMeasure μ] {N : T → ℤ → ℝ≥0 → ℕ}
  {A : T → ℤ × ℕ → Bool} {c : ℝ} {n : ℕ → ℝ}
  {P : Measure Ω} [IsProbabilityMeasure P] {K : Ω → Field} {h : ℝ}

abbrev Segment (R : ℝ) := ↥(Icc (-R) R)
abbrev Square (R : ℝ) := Segment R × Segment R

private def embed {R : ℝ} (_hR : 1 ≤ R) (hh : 0 < h) :
    C(Square R, spaceTimeBox (max R h) (min 1 h)) where
  toFun p := ⟨![0, (p.1 : ℝ), h, (p.2 : ℝ)], by
    constructor
    · intro a
      fin_cases a
      · simpa using (show 0 ≤ max R h from le_max_of_le_right hh.le)
      · exact (abs_le.mpr p.1.2).trans (le_max_left _ _)
      · simp [abs_of_pos hh]
      · exact (abs_le.mpr p.2.2).trans (le_max_left _ _)
    · simp⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro a
    fin_cases a <;> simp <;> fun_prop

theorem sliceLimit (hl : LatticeLimit μ N A c n P K) (hh : 0 < h) :
    StationarySliceLimit μ N A c n h P K := by
  intro R hR
  have hm : 1 ≤ max R h := hR.trans (le_max_left _ _)
  have he : 0 < min 1 h := lt_min one_pos hh
  obtain ⟨I, L, hI, hL, hconv⟩ := hl.boxes _ _ hm he (min_le_left _ _)
  let e := embed hR hh
  refine ⟨fun m w => (I m w).comp e, fun ω => (L ω).comp e,
    fun ω x y => hL ω (e (x, y)),
    hconv.continuous_comp (ContinuousMap.continuous_precomp e), ?_⟩
  intro ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (hl.close _ _ hm he (min_le_left _ _) ε hε) (fun _ => bot_le) (fun m => measure_mono ?_)
  intro w hw
  by_contra hn
  apply hw
  intro i j hi hj
  let z := e (⟨_, hi⟩, ⟨_, hj⟩)
  have hz : latticePoint (n m) 0 h i j ∈ spaceTimeBox (max R h) (min 1 h) := z.2
  have hno := fun hbad => hn (show FarFromField (wholeAxis N A w) c (n m)
    (max R h) (min 1 h) ε from ⟨0, h, i, j, hz, hbad⟩)
  change _ ∧ |rescaledReward _ _ _ _ _ _ _ - I m w z| ≤ ε
  rw [hI]
  exact ⟨Classical.byContradiction fun hg => hno (Or.inl hg), not_lt.mp fun hx => hno (Or.inr hx)⟩

omit [IsProbabilityMeasure P] in
theorem sliceStrip (hk : CandidateField P K) (hh : 0 < h) : StationarySliceStrip P K h := by
  obtain ⟨a, b, k, ha, hb, hs⟩ := hk.strip
  exact ⟨a, b, k, ha, hb, fun x u hu => hs h x u hh hu⟩

/-- The same clocks and subsequence work for every deterministic duration. -/
theorem zeroDrift_of_slices (hb : StationaryBTarget)
    {α : unitInterval} (hα : 0 < (α : ℝ)) {v : ℝ → ℝ} (hv : Mix.PhysicalSpeed.{0} α v)
    {D : ℝ≥0} (hD : StepVarianceAt.{0} α D) (hd : 0 < D) (hm : MarkedClocks α μ N A)
    (hp : ∀ m, 0 < n m) (hn : Tendsto n atTop atTop)
    (hk : CandidateField P K) (hl : LatticeLimit μ N A (v 0) n P K) :
    ZeroDrift P K D := by
  intro t ht S _ Q _ B hB
  exact (hb α hα v D hv hD hd T μ N A hm n hp hn Ω P K t ht
    (sliceLimit hl ht) (sliceStrip hk ht) S Q B hB).2

end StationaryB
end TetrominoDeposition.Goe
