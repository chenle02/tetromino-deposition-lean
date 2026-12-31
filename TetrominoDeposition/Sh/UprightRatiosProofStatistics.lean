/-
Le Chen. T:sh-order, I10b. P:sh-bar-count II. Book, Chapter 20. Negative-part loss from
the mean absolute deviation.
-/
module

public import TetrominoDeposition.Sh.UprightRatiosProofSpatial
public import TetrominoDeposition.Cell.PhysicalConfinement.DriftStats

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Sh.Upright.Ratios

open Graphical
open Shells Shells.Variables
open Cell (Bits)

open Cell.PhysicalConfinement (FlatStats)
open Cell (scoreFromZero)
universe u

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {g B : ℝ → ℝ}

def flatOrigin (N : Ω → Counts) (t : Time) (v b : ℝ) (ω : Ω) : ℝ :=
  (scoreFromZero N (fun _ => M) .output 0 0 t ω - (t:ℝ)*v) / b

lemma loss {X Y : Ω → ℝ} {m b c : ℝ} (hb : 0 < b) (hX : Integrable X P)
    (hm : (∫ ω, X ω ∂P) ≤ m) (hY : Integrable Y P)
    (he : Y =ᵐ[P] fun ω => (4 * X ω - 4 * m)/b)
    (hl : c*b ≤ ∫ ω, |X ω - ∫ a, X a ∂P| ∂P) :
    2*c ≤ ∫ ω, max (-Y ω) 0 ∂P := by
  let Z := fun ω => (∫ a, X a ∂P) - X ω
  have hi : Integrable Z P := (integrable_const _).sub hX
  have h₀ : (∫ ω, Z ω ∂P) = 0 := by
    simp [Z,integral_sub (integrable_const _) hX]
  have h₁ : c*b ≤ 2 * ∫ ω, max (Z ω) 0 ∂P := by
    have h₂ := integral_abs_eq_two_mul_integral_posPart_sub_integral hi
    rw [h₀,sub_zero] at h₂
    simp only [PosPart.posPart] at h₂
    rw [← h₂]
    simpa only [Z,abs_sub_comm] using hl
  have h₂ : (∫ ω, 4*max (Z ω) 0 ∂P) ≤ ∫ ω, b*max (-Y ω) 0 ∂P := by
    refine integral_mono_ae ((hi.sup (integrable_const 0)).const_mul 4)
      ((hY.neg.sup (integrable_const 0)).const_mul b) ?_
    filter_upwards [he] with ω h
    rw [mul_max_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 4),mul_zero]
    have h₃ := mul_le_mul_of_nonneg_left (le_max_left (-Y ω) 0) hb.le
    refine max_le ?_ (mul_nonneg hb.le (le_max_right _ _))
    dsimp [Z]
    rw [h] at h₃ ⊢
    rw [mul_neg,mul_div_cancel₀ _ hb.ne'] at h₃
    linarith only [hm,h₃]
  rw [integral_const_mul,integral_const_mul] at h₂
  apply le_of_mul_le_mul_left _ hb
  linarith only [h₁,h₂]

lemma flat_tail {v t₀ C c : ℝ} (hn : Clocks P N) (h : WindowTail P N v B t₀ C c)
    (t : Time) (ht : t₀ ≤ (t:ℝ)) (hpos : 0 < B t) (z : ℝ) (hz : 1 ≤ z) :
    P.real {ω | z*B t < |scoreFromZero N (fun _ => M) .output 0 0 t ω - (t:ℝ)*v|} ≤
      C * Real.exp (-(c*z)) := by
  refine (Cell.real_event_le ?_).trans (h t ht 0 z hz)
  filter_upwards [Cell.search_event hn] with ω hw hb htest
  obtain ⟨x,q,hq,he⟩ := Cell.FixedTails.attain (m := M) hw.1 (Cell.initialWindow t) 0 0
  have h₁ := htest.1 x 0 q (by simp [sq_nonneg]) hq
  have h₂ := htest.2
  simp only [Int.cast_zero,sub_zero,NNReal.coe_zero,zero_mul,add_zero] at h₁ he
  apply not_lt_of_ge _ hb
  change |Cell.lineScore _ _ _ _ _ _ - _| ≤ _
  rw [abs_le]
  have h₃ : 0 ≤ |(x:ℝ)| / (2*B t) := by positivity
  constructor <;> linarith only [he,h₁,h₂,h₃]

def Statistics (v B : ℝ → ℝ) : Prop :=
  ∃ d L t₀ : ℝ, 0 < d ∧
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : Ω → Counts), Clocks P N → ∀ t : Time, t₀ ≤ (t:ℝ) →
        FlatStats P (flatOrigin N t (v 0) (B t)) d L

lemma statistics (hB : Cell.PhysicalScaleProps g B) (h : Speed.{u} g)
    (hp : Preliminary.{u} B) (hw : Windows.{u} (velocity g) (width B)) :
    Statistics.{u} (velocity g) (width B) := by
  obtain ⟨t₀,A,a,hA,ha,hw⟩ := hw
  obtain ⟨_,c,_,t₁,_,hc,_,ht₁,_,hL⟩ := hp
  refine ⟨2*c,2*Cell.FixedVariance.weight A a,max t₀ t₁,by positivity,?_⟩
  intro Ω _ P _ N hn t ht
  obtain ⟨ht₀,ht'⟩ := max_le_iff.mp ht
  have htpos := one_pos.trans_le (ht₁.trans ht')
  have hb := (units hB).1 t htpos
  let X := field N t 0 0
  let m := (t:ℝ)*g 0
  let b := width B t
  let Z := flatOrigin N t (velocity g 0) b
  have hi : Integrable X P := ((h.2.2.2 Ω P N hn).2 0).1 t 0
  have hm : (∫ ω, X ω ∂P) ≤ m := ((h.2.2.2 Ω P N hn).2 0).2.1 t
  have he : Z =ᵐ[P] fun ω => (4 * X ω - 4 * m)/b := by
    filter_upwards [four hn t 0] with ω hω
    dsimp only [Z,flatOrigin,X,m]
    rw [hω,velocity_zero,mul_left_comm (t:ℝ)]
  have hI := ((hi.const_mul (4:ℝ)).sub (integrable_const (4*m))).div_const b
  have hZ : Integrable Z P := hI.congr he.symm
  have hj := ((hi.const_mul (4:ℝ)).congr (four hn t 0).symm).sub
    (integrable_const ((t:ℝ)*velocity g 0))
  obtain ⟨h2,hb2⟩ := Cell.FixedVariance.second hj.aemeasurable hA ha hb
    (flat_tail hn (hw Ω P N hn) t ht₀ hb)
  refine ⟨hZ,?_,loss hb hi hm hZ he ((mul_le_mul_of_nonneg_left (width_bounds hB htpos).2 hc.le).trans
    (hL Ω P N hn t ht').2.1),?_,?_⟩
  · rw [integral_congr_ae he,integral_div,integral_sub (hi.const_mul _) (integrable_const _),
      integral_const_mul,integral_const,probReal_univ,one_smul]
    exact div_nonpos_of_nonpos_of_nonneg (by linarith only [hm]) hb.le
  · simpa only [flatOrigin,div_pow,Pi.sub_apply] using h2.div_const (width B t ^ 2)
  · simp only [flatOrigin,div_pow,integral_div]
    exact (div_le_iff₀ (by positivity)).mpr hb2

end TetrominoDeposition.Sh.Upright.Ratios
