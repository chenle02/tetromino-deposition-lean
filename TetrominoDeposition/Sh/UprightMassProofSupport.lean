/-
Le Chen. T:sh-order, I12d. P:sh-bar-exchange, B4. Finite mass from the simultaneous reach
and depth bounds. Adapts the bounded cut integration of Sh.CutMass.CrudeMass. Book, Chapter
20.
-/
module

public import TetrominoDeposition.Sh.UprightMassProofSections

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology Classical

namespace TetrominoDeposition.Sh.Upright.Cuts

namespace Mass

open Graphical (Counts Time Clocks good)
open Shells.Variables (Scales)
open Exchange (Cut cuts)

universe u

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {S : Scales} {d : Data} {m : Counts} {o : Cut}
  {C₀ c₀ C₅ P₅ D₀ p ε J ζ : ℝ}

variable {s : Exchange.Sample Ω} {ω : Ω} {R : ℝ}

lemma Reads.support (h : Reads s d m ω) (hr : s.Regular) (cap : Witness.PriceCap)
    (h1 : 1 ≤ R) (hk : d.portSize m ≤ R) :
    ∀ᵐ o ∂cuts 1 d.H, 0 < d.weight m o →
      d.weight m o ≤ 150 * R^2 ∧ |(o.2 : ℝ)| ≤ 2*R := by
  have ht := h.2.1.trans_le hk
  have ha := (hr.sizes ω).1
  have hb := (hr.sizes ω).2
  filter_upwards [h.2.2] with o ho hp
  obtain ⟨hx,hy,hz⟩ := cap _ ho.1 hp
  rw [← ho.2.1] at hz
  rw [← ho.2.2.1] at hx
  change (d.atCut m o).data.X o.2 ≤ 16 * (2 + s.steps ω)^2 at hx
  have hu : (2 + s.steps ω)^2 ≤ (3*R)^2 :=
    pow_le_pow_left₀ (by linarith) (by linarith) _
  constructor
  · change (d.atCut m o).data.X o.2 + (d.atCut m o).Y ≤ _
    nlinarith [one_le_pow₀ h1 (n := 2)]
  · exact hz.trans (by linarith)

lemma Reads.mass_bound (h : Reads s d m ω) (hr : s.Regular) (cap : Witness.PriceCap)
    (h1 : 1 ≤ (d.H : ℝ)) (hT : (d.H : ℝ) ≤ R) (hk : d.portSize m ≤ R) :
    Integrable (d.weight m) (cuts 1 d.H) ∧ ‖d.mass m univ‖ ≤ 10^3 * R^4 := by
  have hr' : 0 ≤ R := by linarith
  have hb := Exchange.cuts_bounded (α := 1) (N := d.H)
    (f := fun o => ENNReal.ofReal (d.weight m o))
    (c := ENNReal.ofReal (150*R^2)) (r := 2*R) (by positivity) (by
      filter_upwards [h.support hr cap (h1.trans hT) hk] with o ho hp
      exact ⟨ENNReal.ofReal_le_ofReal (ho (ENNReal.ofReal_ne_zero_iff.mp hp)).1,
        (ho (ENNReal.ofReal_ne_zero_iff.mp hp)).2⟩)
  have hn := Eventually.of_forall (f := ae (cuts 1 d.H)) (weight_nonneg d m)
  refine ⟨⟨h.weight_meas hr,(hasFiniteIntegral_iff_ofReal hn).mpr
    (hb.trans_lt (by finiteness))⟩,?_⟩
  rw [Real.norm_eq_abs,abs_of_nonneg (mass_nonneg _ _ _),Data.mass,Measure.restrict_univ,
    integral_eq_lintegral_of_nonneg_ae hn (h.weight_meas hr)]
  refine (ENNReal.toReal_mono (by finiteness) hb).trans ?_
  simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity : 0 ≤ 150*R^2),
    ENNReal.toReal_ofReal zero_le_one, ENNReal.toReal_ofReal (show 0 ≤ (d.H:ℝ) from d.H.2),
    ENNReal.toReal_ofReal (by positivity : 0 ≤ 2*(2*R)+1),one_mul]
  calc
    _ ≤ 150 * R^2 * (R * (5*R)) := by gcongr; linarith
    _ ≤ 10^3 * R^4 := by nlinarith [show 0 ≤ R^4 by positivity]

lemma sections (U : PriceUnits) (cap : Witness.PriceCap) (hN : Clocks P N)
    (hd : d.Allowed S C₀ c₀) :
    ∀ᵐ ω ∂P, Integrable (d.weight (N ω)) (cuts 1 d.H) ∧
      ∀ L : ℝ, 0 < L → Integrable (d.removed (N ω) L) (cuts 1 d.H) ∧
        d.loss (N ω) L ∈ Icc 0 (d.mass (N ω) univ) := by
  obtain ⟨s,hr,h⟩ := read U hN hd
  filter_upwards [h] with ω hw
  have hi := (hw.mass_bound hr cap (hd.1.trans hd.2.1)
    (le_max_left _ (d.portSize (N ω))) (le_max_right _ _)).1
  exact ⟨hi,fun _ hL => hw.loss_range hr hL hi⟩

end Mass

end TetrominoDeposition.Sh.Upright.Cuts
