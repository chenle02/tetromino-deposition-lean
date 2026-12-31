/- Le Chen. Absolute deviation at neighboring slopes. Adapts Speed.AssociationProof and
Mix.ZeroTails.Moments. -/
module

public import TetrominoDeposition.Sh.Rays.Tails.Association
public import TetrominoDeposition.Mix.ZeroTails.Moments
public import TetrominoDeposition.Speed.AssociationProof

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Sh.Rays.Tail

open Graphical Cell

open Mix.ZeroTails (assoc_size size_shift add_int)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {g : ℝ → ℝ}

lemma site_zero (h : Clocks P N) (v c : ℝ) (y : ℤ) (s : Time) :
    ∫ ω, |anchorScore N s v y ω - c| ∂P = ∫ ω, |anchorScore N s v 0 ω - c| ∂P := by
  have h₀ := (Anchor.anchorLaws 1 (by simp) _ P N h).1 y
  have m₀ : Measurable fun X : AnchorField => (X 0 (initialWindow s)).2 .output v :=
    measurable_id.eval.eval.snd.eval.eval
  have m : Measurable fun X : AnchorField => |(X 0 (initialWindow s)).2 .output v - c| :=
    by simpa only [Real.norm_eq_abs] using (m₀.sub_const c).norm
  simpa only [comp_def,shift,zero_add,anchorField,anchorScore] using (h₀.comp m).integral_eq

lemma pair_zero (h : Clocks P N) (v w : ℝ) (s : Time)
    (hX : Integrable (anchorScore N s v 0) P) (hY : Integrable (anchorScore N s w 0) P) :
    ∫ ω, |anchorScore N s v 0 ω - ∫ ω, anchorScore N s v 0 ω ∂P| ∂P ≤
      ∫ ω, |anchorScore N s v 0 ω + anchorScore N s w 0 ω -
        (∫ ω, anchorScore N s v 0 ω ∂P + ∫ ω, anchorScore N s w 0 ω ∂P)| ∂P := by
  refine assoc_size hX hY ?_
  let X := anchorScore N s v 0
  let Y := anchorScore N s w 0
  let c := ∫ ω, X ω ∂P
  change P.real {ω | c < X ω} * (∫ ω, Y ω ∂P) ≤ ∫ ω in {ω | c < X ω}, Y ω ∂P
  set X' := hX.aemeasurable.mk X
  set Y' := hY.aemeasurable.mk Y
  have mX : Measurable X' := hX.aemeasurable.measurable_mk
  have mY : Measurable Y' := hY.aemeasurable.measurable_mk
  have eX : X =ᵐ[P] X' := hX.aemeasurable.ae_eq_mk
  have eY : Y =ᵐ[P] Y' := hY.aemeasurable.ae_eq_mk
  have hA := Speed.lt_set_ae eX c
  have ha : ∀ r : ℝ, P.real {ω | c < X' ω} * P.real {ω | r < Y' ω} ≤
      P.real {ω | c < X' ω ∧ r < Y' ω} := by
    intro r
    have k := kernel_assoc h s v w c r
    have hB := Speed.lt_set_ae eY r
    rw [measureReal_congr hA, measureReal_congr hB,
      show {ω | c < X ω ∧ r < Y ω} = {ω | c < X ω} ∩ {ω | r < Y ω} from rfl,
      measureReal_congr (hA.inter hB)] at k
    exact k
  have key := Speed.level_assoc mX mY (hY.congr eY) ha
  rw [integral_congr_ae eY, setIntegral_congr_set hA,
    integral_congr_ae (ae_restrict_of_ae eY), measureReal_congr hA]
  exact key

lemma straight_convex {n : Counts} (hn : good n) (b θ : ℝ) (y : ℤ) (t : Time) :
    2 * score 1 n full y (initialWindow t) .output b ≤
      score 1 n full y (initialWindow t) .output (b + θ) +
      score 1 n full y (initialWindow t) .output (b - θ) := by
  obtain ⟨x,v,hp,e⟩ := (score_greatest hn t b y).1
  have h₁ := (score_greatest hn t (b+θ) y).2 ⟨x,v,hp,rfl⟩
  have h₂ := (score_greatest hn t (b-θ) y).2 ⟨x,v,hp,rfl⟩
  linarith

theorem near_size (h : Clocks P N)
    (hi : ∀ t u i, Integrable (anchorScore N t u i) P)
    (hmn : ∀ (t : Time) u, anchorMean P N t u ≤ t * g u) {b θ ν : ℝ}
    (plus : g (b + θ) = g b + ν * θ) (minus : g (b - θ) = g b - ν * θ) (y : ℤ) (s : Time) :
    ∫ ω, |anchorScore N s (b + θ) y ω - s * g (b + θ)| ∂P ≤
      12 * ∫ ω, |anchorScore N s b 0 ω - s * g b| ∂P := by
  rw [site_zero h]
  have hp := hmn s (b + θ)
  have hm := hmn s (b - θ)
  have pair := pair_zero h (b + θ) (b - θ) s (hi _ _ _) (hi _ _ _)
  set X := anchorScore N s (b + θ) 0
  set Y := anchorScore N s (b - θ) 0
  set Z := fun ω => anchorScore N s b 0 ω - s * g b
  have iX : Integrable X P := hi _ _ _
  have iY : Integrable Y P := hi _ _ _
  have iZ : Integrable Z P := (hi _ _ _).sub (integrable_const _)
  set p := anchorMean P N s (b + θ)
  set q := anchorMean P N s (b - θ)
  have mX : ∫ ω, X ω ∂P = p := rfl
  have mY : ∫ ω, Y ω ∂P = q := rfl
  rw [mX, mY] at pair
  set k := 2 * (s * g b)
  have hk : s * g (b + θ) + s * g (b - θ) = k := by rw [plus, minus]; ring
  have iR : Integrable (fun ω => X ω + Y ω - k) P := (add_int iX iY).sub (integrable_const _)
  have mR : ∫ ω, (X ω + Y ω - k) ∂P = p + q - k := by
    rw [integral_sub (add_int iX iY) (integrable_const _), integral_add iX iY, mX, mY]; simp
  have low : ∀ᵐ ω ∂P, |X ω + Y ω - k| ≤ (X ω + Y ω - k) + 4 * |Z ω| := by
    filter_upwards [search_event h] with ω hω
    have c := straight_convex hω.1 b θ 0 s
    have : 2 * Z ω ≤ X ω + Y ω - k := by simp only [Z, X, Y, k, anchorScore]; linarith
    rw [abs_le]
    constructor <;> linarith [neg_abs_le (Z ω), abs_nonneg (Z ω)]
  have size : ∫ ω, |X ω + Y ω - k| ∂P ≤ (p + q - k) + 4 * ∫ ω, |Z ω| ∂P := by
    calc _ ≤ ∫ ω, ((X ω + Y ω - k) + 4 * |Z ω|) ∂P :=
          integral_mono_ae iR.abs (iR.add (iZ.abs.const_mul 4)) low
      _ = _ := by rw [integral_add iR (iZ.abs.const_mul 4), mR, integral_const_mul]
  have mean_abs : |p + q - k| ≤ ∫ ω, |X ω + Y ω - k| ∂P := by
    rw [← mR]; exact abs_integral_le_integral_abs
  have a := size_shift (add_int iX iY) (p + q) k
  rw [abs_sub_comm k] at a
  have c := size_shift iX (s * g (b + θ)) p
  have d : |p - s * g (b + θ)| ≤ |p + q - k| := by
    rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
    linarith
  have e : |p + q - k| = -(p + q - k) := abs_of_nonpos (by linarith)
  have f : 0 ≤ ∫ ω, |Z ω| ∂P := integral_nonneg fun ω => abs_nonneg _
  change ∫ ω, |X ω - s * g (b + θ)| ∂P ≤ 12 * ∫ ω, |Z ω| ∂P
  linarith

end TetrominoDeposition.Sh.Rays.Tail
