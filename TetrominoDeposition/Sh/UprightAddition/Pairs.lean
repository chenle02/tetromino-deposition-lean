/-
Le Chen. T:sh-order, I11c. Union over translates and condition the joint failure bound. Book,
Chapter 20. Adapts Shells.Common.LevelPairs and LevelTest.
-/
module

public import TetrominoDeposition.Sh.UprightAddition.Cover
public import TetrominoDeposition.Sh.UprightAddition.Penalty

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal

namespace TetrominoDeposition.Sh.A3

open Shells
open Cell (AxisZ)
open Shells.Variables (Scales)
open Shells.Common (Segment)

open Common (shifts shifts_card)
variable {Ω : Type*} [MeasurableSpace Ω] (D : Supply Ω)
  {u b W y x L : ℝ} {E F : Set AxisZ}

lemma translated_pairs (hb : 0 < b) (hw : 4 ≤ W) (hx : 0 < x) (hl : 0 < L)
    (he : Reads (Reaches D.pay (D.v 0) u b W x y) E) :
    D.P.real {ω | Limits D.pay (D.v 0) u b y W L (D.f ω) ∧
      Separate D.pay (D.v 0) u (u+b) (3*W) x y y (D.f ω)} ≤ 10000*(D.μ.real E)^2 := by
  obtain ⟨B,hB,h⟩ := D.uses u (u+b) (lt_add_of_pos_right _ hb) W x y (by linarith) hx
  choose A hA using h
  let T (i j : ℤ) := D.f ⁻¹' (A i j)
  let U (i : ℤ) := ⋃ j ∈ shifts W, T i j
  have ht (i j : ℤ) : D.P.real (T i j) ≤ (D.μ.real E)^2 := by
    unfold T
    rw [D.transport (hA i j).1.1,D.measures he hB]
    unfold Measure.real
    rw [← ENNReal.toReal_pow]
    exact ENNReal.toReal_mono (ENNReal.pow_ne_top (measure_ne_top _ _)) (hA i j).2
  have hs : ((shifts W).card:ℝ) ≤ 100 := by exact_mod_cast shifts_card W
  have hu (i : ℤ) : D.P.real (U i) ≤ 100*(D.μ.real E)^2 := by
    refine (measureReal_biUnion_finset_le _ (T i)).trans
      ((Finset.sum_le_sum fun j _ => ht i j).trans ?_)
    rw [Finset.sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hs (sq_nonneg _)
  refine le_trans ?_ ((measureReal_biUnion_finset_le (shifts W) U).trans
    ((Finset.sum_le_sum fun i _ => hu i).trans ?_))
  · apply ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
    filter_upwards [D.reg] with ω hω hbad
    obtain ⟨hd,p,q,hp,hq,ha⟩ := hbad
    have hc := cover_success (D.cut _ hω.1) hw hl hx hd.1 hd.2
    obtain ⟨i,hi,hp'⟩ := hc p hp
    obtain ⟨j,hj,hq'⟩ := hc q hq
    exact mem_iUnion₂.mpr ⟨i,hi,mem_iUnion₂.mpr ⟨j,hj,
      ((hA i j).1.2 _ hω.1).mpr ⟨p,q,hp',hq',ha⟩⟩⟩
  · rw [Finset.sum_const,nsmul_eq_mul]
    linarith only [mul_le_mul_of_nonneg_right hs (sq_nonneg (D.μ.real E))]

variable {B m h ξ K : ℝ}

def Fit (A : Payment) (μ : Measure AxisZ) (v B W m ξ K u y b L h : ℝ) : Prop :=
  ∀ E, Reads (Reaches A v u b W h y) E → K⁻¹ ≤ μ.real E ∧
    ∀ H, Reads (Requirements A v B W m u y b L h) H →
      μ.real (E \ H) ≤ ξ/2 * μ.real E

lemma relative_failure {δ : ℝ} {E F : Set AxisZ}
    (hb : 0 < b) (hw : 4 ≤ W) (hx : 0 < h-m*B) (hl : 0 < L)
    (hδ : 2*δ ≤ ξ/2)
    (he : Reads (Reaches D.pay (D.v 0) u b W h y) E)
    (hf : Reads (Reaches D.pay (D.v 0) u b W (h-m*B) y) F)
    (hmass : K⁻¹ ≤ D.μ.real E)
    (hr : 10000*(D.μ.real F)^2 ≤ δ*D.μ.real E)
    (hp : D.P.real {ω | ¬ Limits D.pay (D.v 0) u b y W L (D.f ω)} ≤ δ*D.μ.real E) :
    Fit D.pay D.μ (D.v 0) B W m ξ K u y b L h := by
  intro E' he'
  rw [← D.measures he he']
  refine ⟨hmass,?_⟩
  intro H hH
  rw [← D.transport (he'.1.diff hH.1)]
  let A := {ω | ¬ Limits D.pay (D.v 0) u b y W L (D.f ω)}
  let T := {ω | Limits D.pay (D.v 0) u b y W L (D.f ω) ∧
      Separate D.pay (D.v 0) u (u+b) (3*W) (h-m*B) y y (D.f ω)}
  have hh : D.f ⁻¹' (E' \ H) ≤ᵐ[D.P] A ∪ T := by
    filter_upwards [D.reg] with ω hω hbad
    by_cases hlim : Limits D.pay (D.v 0) u b y W L (D.f ω)
    · right
      refine ⟨hlim,?_⟩
      by_contra hn
      apply hbad.2
      obtain ⟨p,hp,h₁,h₂,h₃,h₄⟩ := (he'.2 _ hω.1).mp hbad.1
      refine (hH.2 _ hω.1).mpr ⟨⟨p,hp,h₁,h₂,?_,h₄⟩,hlim.1,hn,hlim.2⟩
      intro c hc
      exact (show |(p.site c:ℝ)-y| ≤ W from h₃ c hc).trans (le_add_of_nonneg_right zero_le_one)
    · exact .inl hlim
  refine (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hh)).trans
    ((measureReal_union_le A T).trans ?_)
  have ht := (translated_pairs D hb hw hx hl hf).trans hr
  exact (add_le_add hp ht).trans (by
    rw [← add_mul,← two_mul]
    exact mul_le_mul_of_nonneg_right hδ measureReal_nonneg)

end TetrominoDeposition.Sh.A3
