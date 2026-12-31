/-
Le Chen. D. Use one fixed power both for the summed bound and for the local tests at
every ω.
-/
module

public import TetrominoDeposition.Sh.Tests.SegmentEngine

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Sh.AnchorTest

open Graphical
open Cell (Window initialWindow moveWindow)

universe u

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts}

open Cell Cell.SpatialTest

/-- Spend half the decay on the polynomial in the scale. Applying
the series estimate at level zero leaves a negative power of y
which the trivial probability bound removes. -/
lemma fixed_power {C c D : ℝ} (hC : 1 ≤ C) (hc : 0 < c) (hD : 0 < D) :
    ∃ K d : ℝ, 0 < K ∧ 0 < d ∧
    ∀ δ R r p a : ℝ, 0 < δ → δ ≤ 1 → 1 ≤ R → 0 ≤ r → p ≤ 1 → 1/2 ≤ a →
      p ≤ C*(1+R)^C*Real.exp (-(c*δ^D*(r+R^a))) →
      p ≤ K*Real.exp (-(d*δ^(2*D)*R^a)) := by
  obtain ⟨K,hK,M,hser⟩ := series_at C 2 le_rfl hC
  obtain ⟨K',hK',ha⟩ := Traced.absorb M K hK.le
  let e := min (c/2) 1
  have he : 0 < e := lt_min (half_pos hc) one_pos
  refine ⟨K',e^2/2,hK',by positivity,?_⟩
  intro δ R r p a hδ hδ' hR hr hp h₁ hb
  let y := e*δ^D
  have hy : 0 < y := mul_pos he (by positivity)
  have hy1 : y ≤ 1 := (mul_le_of_le_one_left (Real.rpow_nonneg hδ.le D) (min_le_right _ _)).trans
    (Real.rpow_le_one hδ.le hδ' hD.le)
  have h₂ : 2*y ≤ c*δ^D := by
    rw [show 2*y = (2*e)*δ^D by unfold y; ring]
    exact mul_le_mul_of_nonneg_right (by linarith only [show e ≤ c/2 from min_le_left _ _])
      (by positivity)
  have hpow : R^(1-(1/2:ℝ)) ≤ R^a :=
    Real.rpow_le_rpow_of_exponent_le hR (by linarith)
  have hx : 0 < R^a := by positivity
  have h₃ := hser y R hy hR 0
  simp only [pow_zero,one_mul,mul_one] at h₃
  have hpoly : C*(1+R)^C * Real.exp (-(y*R^(1-(1/2:ℝ)))) ≤ K/y^M := by
    apply le_of_mul_le_mul_right _ (Real.exp_pos (-(y*R)))
    rw [mul_assoc,← Real.exp_add,show -(y*R^(1-(1/2:ℝ))) + -(y*R) =
      -(y*(R+R^(1-(1/2:ℝ)))) by ring]
    exact h₃
  have ht : p ≤ K/y^M * Real.exp (-(y*R^a)) := by
    refine hb.trans (le_trans ?_ (mul_le_mul_of_nonneg_right hpoly (Real.exp_pos _).le))
    rw [mul_assoc (C*(1+R)^C),← Real.exp_add]
    apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
    linarith only [mul_le_mul_of_nonneg_left hpow hy.le,
      mul_le_mul_of_nonneg_right h₂ hx.le,mul_nonneg (show 0 ≤ c*δ^D by positivity) hr]
  have hh := ha y (R^a) p hy hy1 hx.le hp ht
  rw [show y^2*R^a/2 = e^2/2*δ^(2*D)*R^a by unfold y; rw [mul_pow,band_pow hδ.le]; ring] at hh
  exact hh

theorem segmentFromSpatial : SegmentFromSpatial.{u} := by
  intro h hs
  obtain ⟨D,hD,H⟩ := segment_engine h hs
  refine ⟨2*D,by positivity,?_,?_⟩
  · obtain ⟨C,c,hC,hc,hF⟩ := H (1/2) (by norm_num) (by norm_num)
    obtain ⟨K,d,hK,hd,hp⟩ := sum_tests.{u} le_rfl hC hc hD
    refine ⟨K,d,hK,hd,?_⟩
    intro t r hr hrt i δ hδ hδ' Ω _ P _ N hn
    obtain ⟨F,_,hf⟩ := hF t r hr hrt i δ hδ hδ'
    obtain ⟨cov,prob⟩ := hf Ω P N hn
    exact hp Ω P _ (fun j => {ω | fieldOf (N ω) full ∈ F j}) δ r hδ hδ'
      (by exact_mod_cast hr) cov prob
  intro om hom hom1
  obtain ⟨C,c,hC,hc,hF⟩ := H (om/4) (by positivity) (by linarith)
  obtain ⟨K,d,hK,hd,hp⟩ := fixed_power hC hc hD
  refine ⟨C+K,d,by linarith,hd,?_⟩
  intro t r hr hrt i δ hδ hδ' R
  obtain ⟨F,hl,hf⟩ := hF t r hr hrt i δ hδ hδ'
  have hR (j : ℕ) : 1 ≤ R j :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ one_le_two) (by exact_mod_cast hr)
  have hck : C ≤ C+K := le_add_of_nonneg_right hK.le
  refine ⟨F,fun j => (hl j).mono (box_mono ?_ ?_),?_⟩
  · exact Real.toNNReal_le_toNNReal (mul_le_mul_of_nonneg_right hck (zero_le_one.trans (hR j)))
  · rw [sub_self,abs_zero,zero_add]
    exact mul_le_mul_of_nonneg_right hck (zero_le_one.trans (hR j))
  intro Ω _ P _ N hn
  obtain ⟨cov,pr⟩ := hf Ω P N hn
  refine ⟨cov,fun j => ?_⟩
  have he := hp δ (R j) r _ (1-om/4) hδ hδ' (hR j) r.coe_nonneg
    measureReal_le_one (by linarith) (pr j)
  refine he.trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
  exact (show K ≤ C+K by linarith).trans (le_mul_of_one_le_right (by linarith)
    (Real.one_le_rpow (by linarith [hR j]) (by positivity)))

end TetrominoDeposition.Sh.AnchorTest
