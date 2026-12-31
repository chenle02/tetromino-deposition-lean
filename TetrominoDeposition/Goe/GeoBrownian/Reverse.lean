/- Le Chen. The reverse minimum and the joint law it uses. The unused levels are present so
both laws live on Weights. -/
module

public import TetrominoDeposition.Goe.GeoBrownian.Minimum
public import TetrominoDeposition.Goe.GeoBrownian.Tape

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Measure Set
open TetrominoDeposition.Goe.ExpLayer

namespace TetrominoDeposition.Goe.Geo.Reverse

variable {T S : Type} [MeasurableSpace T] [MeasurableSpace S]
  {μ : Measure T} {Q : Measure S} [IsProbabilityMeasure μ] [IsProbabilityMeasure Q]
  {w : T → Weights} {W : S → ℤ → ℝ} {a b : ℝ}

private lemma same_weights (hw : FairWeights μ w) (L : ℕ) :
    IdentDistrib (fun t => w t ∘ addr L) w μ μ := by
  have hw' : Measurable (fun t => w t ∘ addr L) := measurable_pi_iff.mpr fun i =>
    (measurable_pi_apply (addr L i)).comp hw.measurable
  refine ⟨hw'.aemeasurable, hw.measurable.aemeasurable, ?_⟩
  have h₁ := (iIndepFun_iff_map_fun_eq_infinitePi_map₀ hw'.aemeasurable).mp
    (hw.independent.precomp (addr_inj L))
  have h₂ := (iIndepFun_iff_map_fun_eq_infinitePi_map₀ hw.measurable.aemeasurable).mp
    hw.independent
  refine h₁.trans (Eq.trans ?_ h₂.symm)
  have eq : (fun i => μ.map (fun t => w t (addr L i))) = fun i => μ.map (fun t => w t i) := by
    funext i
    exact (hw.law _).map_eq.trans (hw.law _).map_eq.symm
  exact congrArg infinitePi eq

private lemma fresh (hw : FairWeights μ w) (mW : Measurable W) (L : ℕ) :
    IdentDistrib (fun p : T × S => (W p.2, w p.1 ∘ addr L))
      (fun p : T × S => (W p.2, w p.1)) (μ.prod Q) (μ.prod Q) := by
  have h := same_weights hw L
  have e : IdentDistrib (fun p : T × S => (w p.1 ∘ addr L, W p.2))
      (fun p : T × S => (w p.1, W p.2)) (μ.prod Q) (μ.prod Q) := by
    refine ⟨h.aemeasurable_fst.comp_fst.prodMk mW.aemeasurable.comp_snd,
      h.aemeasurable_snd.comp_fst.prodMk mW.aemeasurable.comp_snd, ?_⟩
    exact (map_prod_map_of_aemeasurable μ Q h.aemeasurable_fst mW.aemeasurable).symm.trans
      ((congrArg (fun m => m.prod (Q.map W)) h.map_eq).trans
        (map_prod_map_of_aemeasurable μ Q h.aemeasurable_snd mW.aemeasurable))
  exact e.comp measurable_swap

def height (W : ℤ → ℝ) (w : Weights) (L : ℕ) : ℤ → ℝ :=
  rows W (layersOf w) L

def freshWeights (W : ℤ → ℝ) (w : Weights) (L : ℕ) : Weights :=
  reverseWeights L (state W (layersOf w) L)

lemma weights_start (L : ℕ) (W : ℤ → ℝ) (w : Weights) :
    reverseWeights L (state W (layersOf w) 0) = w ∘ addr L := by
  funext p
  simp [reverseWeights, state, layersOf, addr]

/-- The row is pinned at the chosen site before we read the reverse array. -/
lemma reverse_law (hr : EdgeRatios a b) (hw : FairWeights μ w)
    (mW : Measurable W) (h : GeoStart (μ.prod Q) a b (fun p => W p.2) (fun p => layersOf (w p.1)))
    (L : ℕ) (s : ℤ) :
    IdentDistrib (fun p : T × S =>
      (fun i => height (W p.2) (w p.1) L (s+i) - height (W p.2) (w p.1) L s,
        freshWeights (W p.2) (w p.1) L))
      (fun p : T × S => (W p.2, w p.1)) (μ.prod Q) (μ.prod Q) := by
  have r := (shifted hr h L s).comp
    (show Measurable (fun t : Tape => (view 0 t, reverseWeights L t)) from
      (view_meas _).prodMk (reverse_meas _))
  have h₁ (p : T × S) : reverseWeights L (state (W p.2) (layersOf (w p.1)) L ∘ shift s) =
      freshWeights (W p.2) (w p.1) L := rfl
  have h₂ (p : T × S) : view 0 (state (W p.2) (layersOf (w p.1)) 0) = W p.2 := by
    rw [view_eq]
    have h₀ : W p.2 0 = 0 := h.pinned p
    simp [rows, h₀]
  change IdentDistrib (fun p : T × S => (view 0 (state (W p.2) (layersOf (w p.1)) L ∘ shift s),
      reverseWeights L (state (W p.2) (layersOf (w p.1)) L ∘ shift s)))
    (fun p : T × S => (view 0 (state (W p.2) (layersOf (w p.1)) 0),
      reverseWeights L (state (W p.2) (layersOf (w p.1)) 0))) _ _ at r
  simp only [view_shift, h₁, h₂, weights_start] at r
  exact r.trans (fresh hw mW L)

/-- With an arbitrary level c subtracted from both profiles. -/
lemma minimum_ae (hr : EdgeRatios a b)
    (h : GeoStart (μ.prod Q) a b (fun p => W p.2) (fun p => layersOf (w p.1)))
    (L : ℕ) :
    ∀ᵐ p ∂μ.prod Q, ∀ (i : ℤ) (c : ℝ),
      let v := freshWeights (W p.2) (w p.1) L
      IsLeast ((fun j => height (W p.2) (w p.1) L (-j) - 2*L - j - c -
          (centred v i 0 L j + v (i,0) - v (j,L))) '' Icc i (i + L))
        (W p.2 (-i) - i - c) := by
  filter_upwards [reverse_integral hr h L] with p hp
  intro i c
  exact minimum (adjacent_rows _ _ hp) i c

end TetrominoDeposition.Goe.Geo.Reverse
