/-
Le Chen. P:sh-chord B5. The fixed 80th power and the scale at two successive lengths. Book,
Chapter 20.
-/
module

public import TetrominoDeposition.Sh.ChordEdge.FullMomentTarget
public import TetrominoDeposition.Sh.ChordEdge.Boxes.Sizes

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal

namespace TetrominoDeposition.Sh.ChordEdge.FullMoment

open Graphical Cell

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {N : Ω → Counts} {B : Ω → Marks} {μ : Measure Mark}
  {r T v M C L c q b ε η d δ A H u a s : ℝ} {n k m : ℕ} {t : Time}

/-- An upper bound for the 80th moment, including integrability of the power. -/
def Bound80 (P : Measure Ω) (Z : Ω → ℝ) (A : ℝ) : Prop :=
  Integrable (fun ω => Z ω ^ 80) P ∧ (∫ ω, Z ω ^ 80 ∂P) ≤ A

lemma Bound80.mono {Z : Ω → ℝ} (h : Bound80 P Z A) (hle : A ≤ L) :
    Bound80 P Z L := ⟨h.1,h.2.trans hle⟩

lemma Bound80.law {Ω' : Type*} [MeasurableSpace Ω'] {Q : Measure Ω'}
    {Z : Ω → ℝ} {W : Ω' → ℝ} (h : Bound80 P Z A) (hd : IdentDistrib Z W P Q) :
    Bound80 Q W A := by
  have hp : IdentDistrib (fun ω => Z ω ^ 80) (fun ω => W ω ^ 80) P Q :=
    hd.comp (measurable_id.pow_const (80:ℕ))
  exact ⟨hp.integrable_snd h.1, hp.integral_eq.symm.trans_le h.2⟩

lemma Bound80.div {Z : Ω → ℝ} (h : Bound80 P Z (q*M^80)) (hM : 0 < M) :
    Bound80 P (fun ω => Z ω / M) q := by
  simp only [Bound80,div_pow,integral_div]
  exact ⟨h.1.div_const _,(div_le_iff₀ (by positivity)).mpr h.2⟩

lemma power_eq {Z : Ω → ℝ} (hz : MemLp Z 80 P) :
    Integrable (fun ω => Z ω ^ 80) P ∧
      (eLpNorm Z 80 P).toReal ^ 80 = ∫ ω, Z ω ^ 80 ∂P := by
  have h : MemLp Z (↑(80:ℕ)) P := by norm_num; exact hz
  have he := h.eLpNorm_eq_integral_rpow_norm (by simp) (by simp)
  have hi := h.integrable_norm_pow (by norm_num)
  have heq (ω : Ω) : |Z ω| ^ 80 = Z ω ^ 80 := (show Even 80 by decide).pow_abs _
  simp only [ENNReal.toReal_natCast, Real.rpow_natCast, Real.norm_eq_abs, heq] at he hi
  have hn : 0 ≤ ∫ ω, Z ω ^ 80 ∂P := integral_nonneg fun _ => by positivity
  refine ⟨hi,?_⟩
  change (eLpNorm Z (↑(80:ℕ)) P).toReal ^ 80 = _
  rw [he,ENNReal.toReal_ofReal (Real.rpow_nonneg hn _),
    Real.rpow_inv_natCast_pow hn (by norm_num : (80:ℕ) ≠ 0)]

lemma power_of_size {Z : Ω → ℝ} (hz : MemLp Z 80 P) (h : (eLpNorm Z 80 P).toReal ≤ M) :
    Bound80 P Z (1*M^80) := by
  obtain ⟨hi,he⟩ := power_eq hz
  exact ⟨hi,by rw [one_mul,← he]; exact pow_le_pow_left₀ ENNReal.toReal_nonneg h _⟩

lemma size_of_power {Z : Ω → ℝ} (hz : MemLp Z 80 P) (hM : 0 ≤ M)
    (h : Bound80 P Z (M^80)) : eLpNorm Z 80 P ≤ ENNReal.ofReal M := by
  have hp := (power_eq hz).2.trans_le h.2
  have ht := le_of_pow_le_pow_left₀ (by norm_num : (80:ℕ) ≠ 0) hM hp
  exact (ENNReal.ofReal_toReal hz.eLpNorm_ne_top).symm.trans_le (ENNReal.ofReal_le_ofReal ht)

lemma scale_mul (ha : 0 ≤ a) (hr : 0 ≤ r) :
    scale μ P N B v T (a*r) = a^(1/16:ℝ) * scale μ P N B v T r := by
  rw [scale,scale,Real.mul_rpow ha hr]
  ring

lemma scale_double (hr : 0 ≤ r) :
    scale μ P N B v T (r+r) ^ 80 = 32 * scale μ P N B v T r ^ 80 := by
  rw [← two_mul,scale_mul (by norm_num) hr,mul_pow,← Real.rpow_mul_natCast (by norm_num)]
  norm_num

/-- One bound q for both normalized 80th moments, on a common range of lengths. -/
def Budget (μ : Measure Mark) (P : Measure Ω) (N : Ω → Counts) (B : Ω → Marks)
    (v q : ℝ) : Prop :=
  ∀ᶠ r : ℝ in atTop, ∀ T : ℝ, r ≤ T →
    let M := scale μ P N B v T r
    Bound80 P (X μ N B v r) (q*M^80) ∧ Bound80 P (Y μ N B v r) (q*M^80)

lemma initial (hs : Sizes μ P N B v) : Budget μ P N B v 1 := by
  filter_upwards [eventually_ge_atTop 1] with r hr
  intro T hT
  obtain ⟨hx,hy,_,hm,_⟩ := (hs T (hr.trans hT)).2 r ⟨hr,hT⟩
  exact ⟨power_of_size hx ((le_max_left _ _).trans hm),
    power_of_size hy ((le_max_right _ _).trans hm)⟩

end TetrominoDeposition.Sh.ChordEdge.FullMoment
