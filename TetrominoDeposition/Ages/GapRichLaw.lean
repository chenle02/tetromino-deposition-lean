/-
Le Chen. Uniform positive probability of a near-speed confined slab. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.GapLong
public import TetrominoDeposition.Ages.GapConfined
public import TetrominoDeposition.Ages.FractionDecay

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Function Filter

namespace TetrominoDeposition.Ages.Diagram

open Graphical Cell

open Confined

universe v

variable {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω} {a t : ℝ}

lemma boxReward_union_law (hk : X.KernelInput) (ha : 0 ≤ a) (ht : 0 ≤ t) (W b : ℝ) :
    X.law.real (X.boxReward a t W b true ∪ X.boxReward a t W b false) =
      X.law.real (X.boxReward 0 t W b true ∪ X.boxReward 0 t W b false) := by
  have he (s : ℝ) := (box_test X s t W b true).union (box_test X s t W b false)
  have hd := (hk.2.1 a ha t ht 0).trans (hk.2.1 0 le_rfl t ht 0).symm
  unfold Measure.real
  rw [measure_congr (he a),measure_congr (he 0)]
  exact congrArg ENNReal.toReal
    (hd.measure_mem_eq ((test_meas X t W b true).union (test_meas X t W b false)))

namespace GapSetup

variable {ν : Measure (Profile ℝ)} {cap ε : ℝ}

lemma rich_piece (G : X.GapSetup ν cap) (he : 0 < ε) :
    ∃ A p : ℝ, 1 ≤ A ∧ 0 < p ∧ ∀ t : ℝ, 1 ≤ t →
      let W := A*X.width 0 (1/8) cap t
      let b := t*X.speed 0-ε*X.envelope 0 (1/8) t
      p ≤ X.law.real (X.boxReward 0 t W b true ∪ X.boxReward 0 t W b false) := by
  obtain ⟨C,hC,hwin⟩ := G.long_winner
  obtain ⟨n,hn,hq⟩ := ((eventually_ge_atTop 1).and (fraction_increase G.hζ (C/ε))).exists
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hn₀ : (0:ℝ) < n := zero_lt_one.trans_le hn'
  have hc : C*(n:ℝ)^(-G.ζ) ≤ ε := by
    rw [Real.rpow_neg hn₀.le,← div_eq_mul_inv,div_le_iff₀ (by positivity)]
    exact (div_le_iff₀' he).mp hq
  refine ⟨C*n,(1/2)/(n:ℝ),one_le_mul_of_one_le_of_one_le hC hn',by positivity,?_⟩
  intro t ht W b
  let q := t*X.speed 0-C*(n:ℝ)^(-G.ζ)*X.envelope 0 (1/8) t
  have hb : b ≤ q := sub_le_sub_left (mul_le_mul_of_nonneg_right hc (G.B_pos ht).le) _
  have hu (pos : Bool) : X.boxReward 0 t W q pos ⊆ X.boxReward 0 t W b pos := by
    rintro ω ⟨x,y,hx,hy,hs,cs,k,hr,hconf,hk⟩
    exact ⟨x,y,hx,hy,hs,cs,k,hr,hconf,hb.trans hk⟩
  have hs := G.long_pieces hC ht n hn (hwin ht n hn)
  have ht₀ := zero_le_one.trans ht
  have he' (j : ℕ) := boxReward_union_law G.kernel
    (mul_nonneg (Nat.cast_nonneg (n-1-j)) ht₀) ht₀ W q
  change (1:ℝ)/2 ≤ ∑ j ∈ Finset.range n, X.law.real
    (X.boxReward (((n-1-j:ℕ):ℝ)*t) t W q true ∪ X.boxReward (((n-1-j:ℕ):ℝ)*t) t W q false) at hs
  simp only [he',Finset.sum_const,Finset.card_range,nsmul_eq_mul] at hs
  exact ((div_le_iff₀' hn₀).mpr hs).trans (measureReal_mono (union_subset_union (hu _) (hu _)))

end GapSetup

end TetrominoDeposition.Ages.Diagram
