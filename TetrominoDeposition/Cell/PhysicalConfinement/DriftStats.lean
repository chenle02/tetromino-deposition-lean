/-
Le Chen. The centred flat score at the origin. Book, Chapter 16 (E:tt-strip-cost).
-/
module

public import TetrominoDeposition.Cell.PhysicalConfinement.Interface
public import TetrominoDeposition.Cell.RealMeanBound
public import TetrominoDeposition.Cell.FixedTailsTilt
public import TetrominoDeposition.Cell.FixedVarianceMoment

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter

namespace TetrominoDeposition.Cell.PhysicalConfinement

open Graphical

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {M : Ω → Bits} {α : unitInterval}
  {t : Time} {v₀ b d η p A a : ℝ}

def FlatStats (P : Measure Ω) (Z : Ω → ℝ) (c L : ℝ) : Prop :=
  Integrable Z P ∧ (∫ ω, Z ω ∂P) ≤ 0 ∧
    c ≤ (∫ ω, max (-Z ω) 0 ∂P) ∧
    Integrable (fun ω => (Z ω)^2) P ∧ (∫ ω, (Z ω)^2 ∂P) ≤ L

def flatOrigin (N : Ω → Counts) (M : Ω → Bits) (t : Time) (v₀ b : ℝ) (ω : Ω) : ℝ :=
  (scoreFromZero N (marks ∘ M) .output 0 0 t ω - (t:ℝ)*v₀) / b

lemma origin_loss (hm : MarkedClocks α P N M)
    (hb : 0 < b) (hd : 0 < d) (hη : 0 < η)
    (hS : p ≤ P.real (shortfallGoodSet N M v₀ b d η t 1))
    (hi : Integrable (flatOrigin N M t v₀ b) P) :
    d * p ≤ ∫ ω, max (-flatOrigin N M t v₀ b ω) 0 ∂P := by
  let X := fun ω => max (-flatOrigin N M t v₀ b ω) 0
  have hj : Integrable X P := hi.neg.sup (integrable_const _)
  refine (mul_le_mul_of_nonneg_left (hS.trans (real_event_le ?_)) hd.le).trans
    (mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall fun ω => le_max_right _ _)
      hj d)
  filter_upwards [search_event hm.1] with ω hω hs
  obtain ⟨x,q,hq,he⟩ := FixedTails.attain (m := marks (M ω)) hω.1 (initialWindow t) 0 0
  have h := hs x 0 q (by simp [sq_nonneg]) hq
  have hn : 0 ≤ η * |(x:ℝ) - (0:ℤ)| / b := by positivity
  change d ≤ max (-flatOrigin N M t v₀ b ω) 0
  apply le_max_of_le_left
  rw [le_neg, flatOrigin, scoreFromZero, Function.comp_apply, he, zero_mul, add_zero, div_le_iff₀ hb]
  linarith only [h,hn]

lemma origin_stats (hm : MarkedClocks α P N M)
    (hv : velocity P N (marks ∘ M) 0 = v₀)
    (hb : 0 < b) (hd : 0 < d) (hη : 0 < η) (hA : 0 < A) (ha : 0 < a)
    (hS : p ≤ P.real (shortfallGoodSet N M v₀ b d η t 1))
    (hF : ∀ z : ℝ, 1 ≤ z → P.real {ω | z*b <
      |scoreFromZero N (marks ∘ M) .output 0 0 t ω - (t:ℝ)*v₀|} ≤ A*Real.exp (-(a*z))) :
    FlatStats P (flatOrigin N M t v₀ b) (d*p) (2*FixedVariance.weight A a) := by
  have hi := fromZero_int (cell_inputs hm) .output 0 0 t
  have hj := hi.sub (integrable_const ((t:ℝ)*v₀))
  have hz : Integrable (flatOrigin N M t v₀ b) P := hj.div_const b
  obtain ⟨h2,hb2⟩ := FixedVariance.second hj.aemeasurable hA ha hb hF
  refine ⟨hz,?_,origin_loss hm hb hd hη hS hz,?_,?_⟩
  · have hu := mean_below_speed (cell_inputs hm) .output 0 0 t
    unfold velocity at hv
    rw [hv] at hu
    unfold flatOrigin
    rw [integral_div,integral_sub hi (integrable_const _),integral_const,probReal_univ,
      one_smul,div_le_iff₀ hb]
    linarith only [hu]
  · simpa only [flatOrigin,div_pow,Pi.sub_apply] using h2.div_const (b^2)
  · simp only [flatOrigin,div_pow,integral_div]
    exact (div_le_iff₀ (by positivity)).mpr hb2

end TetrominoDeposition.Cell.PhysicalConfinement
