/- Transfer from the compact field limit to the height from flat data. -/
module

public import TetrominoDeposition.Goe.FlatFromReferenceMaximum
public import TetrominoDeposition.Goe.FlatFromReferenceStarts

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal Topology ENNReal

namespace TetrominoDeposition.Goe

namespace FlatTransfer
open Graphical Cell StationaryB

variable {T Ω : Type} [MeasurableSpace T] [MeasurableSpace Ω]
  {μ : Measure T} [IsProbabilityMeasure μ] {N : T → Counts} {A : T → Bits}
  {α : unitInterval} {v : ℝ → ℝ} {H : T → Heights} {n : ℕ → ℝ}
  {P : Measure Ω} [IsProbabilityMeasure P] {K : Ω → Field}

private def Wins (k : Field) (R : ℝ) : Prop :=
  IsGreatest (range fun x => k 0 x 1 0) (value k) ∧
    ∃ x, |x| < R ∧ k 0 x 1 0 = value k

omit [MeasurableSpace T] in
private lemma limit_on_paths {R c : ℝ} {k : Field} {L : C(Square R, ℝ)}
    {I : ℕ → C(Square R, ℝ)} {w : ℕ → T × T}
    (hR : 1 ≤ R) (hp : ∀ m, 0 < n m) (hn : Tendsto n atTop atTop)
    (hl : ∀ x y, L (x,y) = step 1 k x y)
    (hw : Wins k R) (ht : Tendsto I atTop (𝓝 L))
    (hg : ∀ m, Local N A H c (n m) R (w m) ∧
      SliceApproximation (wholeAxis N A (w m)) c (n m) 1 R (tol m) (I m)) :
    Tendsto (fun m => readout H c (n m) (w m)) atTop (𝓝 (value k)) := by
  have h0 : |(0:ℝ)| < R := by simpa using zero_lt_one.trans_le hR
  refine test_limit (I := I) (L := L) (X := fun _ => 0) (b := 0)
    hp hn h0 (ht.prodMk_nhds tendsto_const_nhds) ?_ ?_ ?_
  · intro m
    obtain ⟨⟨hgood,he,hi⟩,ha⟩ := hg m
    rw [he, show index (n m) 0 = 0 by simp [index]]
    refine test_level (p := sample (w m)) (hp _) one_pos hgood ?_ ?_ ha hi
    · intro x
      simp [scaledPath, interpolated, sample]
    · simpa [site] using h0.le
  · intro x
    rw [hl, zero_apply, zero_add]
    exact hw.1.2 ⟨x,rfl⟩
  · obtain ⟨x,hx,he⟩ := hw.2
    refine ⟨⟨x,abs_le.mp hx.le⟩, hx, ?_⟩
    rw [hl, zero_apply, zero_add]
    exact he

/-- Closed sets are tested at a fixed radius R. Only the lattice localization
and the interpolation error cost probability on the clock space. -/
private lemma closed_square {R c δ : ℝ} (hR : 1 ≤ R) (hd : 0 < δ)
    (hp : ∀ m, 0 < n m) (hn : Tendsto n atTop atTop)
    (lim : StationarySliceLimit μ N A c n 1 P K)
    (hgood : ∀ᶠ m in atTop, Often (μ.prod μ) (δ/2) (Local N A H c (n m) R))
    {C : Set ℝ} (hc : IsClosed C) :
    ∃ U : Set Ω, NullMeasurableSet U P ∧
      (∀ᵐ ω ∂P, ω ∈ U → Wins (K ω) R → value (K ω) ∈ C) ∧
      limsup (fun m => (μ.prod μ) ((readout H c (n m)) ⁻¹' C)) atTop ≤
        P U + ENNReal.ofReal δ := by
  obtain ⟨I,L,hL,hconv,hclose⟩ := lim R hR
  let G := fun j m w => Local N A H c (n m) R w ∧
    SliceApproximation (wholeAxis N A w) c (n m) 1 R (tol j) (I m w)
  refine closed_upper hconv (fun m => readout H c (n m)) (fun ω => value (K ω))
    G ?_ (δ := δ) ?_ (fun ω => Wins (K ω) R) ?_ hc
  · intro i j hij m w hw
    refine ⟨hw.1, ?_⟩
    intro l l' hl hl'
    have h := hw.2 l l' hl hl'
    exact ⟨h.1, h.2.trans (tol_anti hij)⟩
  · intro j
    have ht := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (hclose _ (tol_pos j))
    rw [ENNReal.toReal_zero] at ht
    filter_upwards [hgood, ht.eventually_le_const (half_pos hd)] with m hm ha
    have h : Often (μ.prod μ) (δ/2) (fun w =>
        SliceApproximation (wholeAxis N A w) c (n m) 1 R (tol j) (I m w)) := ha
    exact (hm.and h).enlarge (by linarith)
  · refine Eventually.of_forall fun ω hω m w htm hw ht => ?_
    exact limit_on_paths (n := n ∘ m) (I := fun j => I (m j) (w j)) hR
      (fun _ => hp _) (hn.comp htm) (hL ω) hω ht hw

/-- Along the very subsequence of U3, the flat lattice height converges to
the time-one flat output before the change of units. -/
theorem flat_limit (lattice : LatticeTarget.{0})
    (ha : 0 < (α : ℝ)) (hv : Mix.PhysicalSpeed.{0} α v) (hm : MarkedClocks α μ N A)
    (hh : FlatSolution μ N A H)
    (hp : ∀ m, 0 < n m) (hn : Tendsto n atTop atTop)
    (hk : CandidateField P K) (lim : LatticeLimit μ N A (v 0) n P K) :
    TendstoInDistribution (fun m => readout H (v 0) (n m)) atTop
      (fun ω => value (K ω)) (fun _ => μ.prod μ) P := by
  refine weak ?_ (measurable_value hk).aemeasurable ?_
  · intro m
    have he : Measurable (fun w : T × T => H w.2 0 (n m).toNNReal) :=
      (hh.1 0 _).1.comp measurable_snd
    have cast : Measurable (fun a : ℕ => (a : ℝ)) := measurable_of_countable _
    exact (((cast.comp he).sub measurable_const).div_const _).aemeasurable
  intro δ hd C hc
  obtain ⟨R₀,hR⟩ := localized lattice ha hv hm hh hn (half_pos hd)
  let r := fun j : ℕ => max 1 (max R₀ (j:ℝ))
  have hr : Tendsto r atTop atTop := tendsto_atTop_mono
    (fun _ => le_max_of_le_right (le_max_right _ _)) tendsto_natCast_atTop_atTop
  refine exhaust (fun j ω => Wins (K ω) (r j)) ?_ ?_
  · filter_upwards [maximum hk] with ω hw
    obtain ⟨x,hx⟩ := hw.1
    filter_upwards [hr.eventually (eventually_gt_atTop |x|)] with j hj using ⟨hw,x,hj,hx⟩
  · intro j
    exact closed_square (R := r j) (le_max_left _ _) hd hp hn (sliceLimit lim one_pos)
      (hR _ (le_max_of_le_right (le_max_left _ _))) hc

end FlatTransfer
end TetrominoDeposition.Goe
