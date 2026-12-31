/-
Le Chen. T:sh-order, I15a. The flat mixed moment of the upright bar. Book, Chapter 20.
The oscillation step follows Sh/FlatComparison/Closure.lean (SQ2 M1).
-/
module

public import TetrominoDeposition.Sh.UprightFlatMixedTarget
public import TetrominoDeposition.Sh.UprightFlatMixedProofScale
public import TetrominoDeposition.Sh.UprightFlatMixedProofPair
public import TetrominoDeposition.Sh.UprightFlatMixedProofGap
public import TetrominoDeposition.Cell.SpatialOscillationClosure

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Set Filter
open scoped Classical ENNReal Topology

namespace TetrominoDeposition.Sh.Upright.FlatSubtraction

open Graphical Cell Gaussian.FlatProof
open Shells.Variables (Scales)

universe u

/-- I15a of P:sh-bar-order. Fix the common constants before all lists,
clock models, bond indices and displacements. I14f supplies the full
determinant on the same horizon as the late bound of B4. -/
theorem _root_.TetrominoDeposition.Sh.uprightFlatMixed : UprightFlatMixed.{u} := by
  intro h8 hp hm hy S g hS P₅ b4 ζ a hz ha had hl h14
  obtain ⟨σ,C,hσ,hC,hevent⟩ := price_comparison hy b4 hz ⟨ha.le,had⟩ hl h14
  obtain ⟨K, hK⟩ := spatial h8
  obtain ⟨Cosc, hCosc, hosc⟩ := spatialOscillation.{u}.1 K 2 (by norm_num)
  have hrpow2 (x : ℝ) : x ^ (2 : ℝ) = x ^ 2 := by norm_num
  have hosq : OscSq.{u} K Cosc := by
    constructor
    · intro Ω _ P _ prof hsp n y hn
      have hm := (hosc Ω P prof hsp n hn y).2.1
      simpa only [hrpow2, sq_abs] using hm
    · intro Ω _ P _ prof hsp n y hn
      have hm := (hosc Ω P prof hsp n hn y).2.2
      simpa only [hrpow2, sq_abs, Real.sq_sqrt (Nat.cast_nonneg n)] using hm

  obtain ⟨c, U, hc, hU, hscale⟩ := schedule hS
  let D := U + C + Cosc + 1
  have hD : 0 < D := by unfold D; positivity
  have hu : U ≤ D := by unfold D; linarith
  have hcd : C ≤ D := by unfold D; linarith
  have hod : Cosc ≤ D := by unfold D; linarith
  refine ⟨σ,hσ,c,D,hc,hD,?_⟩
  filter_upwards [eventually_ge_atTop 1, hscale, (large hS).eventually hevent]
    with m hm1 hs hctrl
  intro s n H d
  obtain ⟨ht₀,hw,hlo,hhi,hp₁,hp₂,h2⟩ := hs
  have h2mn : 2*m ≤ n := h2
  have hn : 1 ≤ n := by omega
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hn₀ := zero_lt_one.trans_le hn'
  have hd : 1 ≤ d := Nat.ceil_pos.mpr (by positivity)
  have hdm : d ≤ m := by
    apply Nat.ceil_le.mpr
    exact mul_le_of_le_one_right (by positivity)
      (Real.rpow_le_one_of_one_le_of_nonpos hn' (neg_nonpos.mpr ha.le))
  have hgap : (n:ℝ)^(-a) * S.W n / 4 ≤ d := by
    apply le_trans _ (Nat.le_ceil _)
    have hu' : S.W n ≤ 2*m := hhi
    nlinarith only [mul_le_mul_of_nonneg_left hu' (by positivity : 0 ≤ (n:ℝ)^(-a)),
      show 0 ≤ (n:ℝ)^(-a)*m by positivity]
  have hmn : (m:ℝ) ≤ n := by exact_mod_cast (show m ≤ n by omega)
  refine ⟨ht₀,hw,hlo,hhi,hp₁,hp₂.trans (mul_le_mul_of_nonneg_right hu (by positivity)),
    hmn.trans (le_mul_of_one_le_left hn₀.le (by unfold D; linarith)),hd,hdm,?_⟩
  intro Ω _ P _ N hN I hi hsub f hf
  have ht : 0 < H := Real.toNNReal_pos.mpr (by positivity)
  have hcmp : CompareAt S P N n ζ a (D * (n:ℝ)^(-σ)) := by
    intro l h hleft hright _ _ pl pr
    exact (hctrl Ω P N hN l h hleft hright pl pr).trans
      (mul_le_mul_of_nonneg_right hcd (by positivity))
  have sub : ∀ j : ℕ, d ≤ j → j < m → Subtraction P N H I hi f j (D * (n:ℝ)^(-σ)) :=
    fun _ hj hjm => subtract_at hp hm hN hcmp hm1 h2mn ha hlo hd hgap hi hsub f hj hjm
  refine ⟨sub, ?_⟩
  intro k _ hkm
  obtain ⟨hint,hbound⟩ :=
    sum_bonds hosq hN (hK Ω P N hN H ht) hi hsub hf hm1 hd (by positivity) sub k hkm
  refine ⟨hint,hbound.trans ?_⟩
  calc (m:ℝ) * (D * (n:ℝ)^(-σ)) + Cosc * m * √((d:ℝ)/m)
      ≤ m * (D * (n:ℝ)^(-σ)) + D * m * √((d:ℝ)/m) := by gcongr
    _ = D * m * ((n:ℝ)^(-σ) + √((d:ℝ)/m)) := by ring

end TetrominoDeposition.Sh.Upright.FlatSubtraction
