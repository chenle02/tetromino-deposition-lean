/- Le Chen. R1. Positive cuts. Book, Chapter 20. -/
module

public import TetrominoDeposition.Sh.PositiveCuts.Moments
public import TetrominoDeposition.Sh.PositiveCuts.Density
public import TetrominoDeposition.Sh.PositiveCuts.Sections
public import TetrominoDeposition.Sh.PositiveCuts.Split
public import TetrominoDeposition.Sh.PositiveCuts.Growth

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory Set Filter Function
open scoped NNReal ENNReal Classical Topology

namespace TetrominoDeposition.Sh.Refill
open Graphical Shells Anchor Exchange Cuts
open Shells.Variables (Scales radius)
universe u v

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {d : Data} {S : Scales} {C b ρ ζ : ℝ}

def Prepared (P : Measure Ω) (N : Ω → Counts) (d : Data) (A : ℝ) :=
  Split (mass P N d) ((cuts 1 d.T).prod P) (ENNReal.ofReal (A*d.n))
    (ENNReal.ofReal (A*d.n^(-19 : ℝ))) (ENNReal.ofReal (d.n^(1/2 : ℝ)))

lemma prepare (hl : AnchorVacancyLaws.{u}) (hw : WitnessBound.{u} S 4 (1/4) C b)
    (hm : MassBound.{u} S 4 (1/4) b) (hb : 0 < b) :
    Uniform.{u} S 4 (1/4) fun A _ _ P N d => Prepared P N d A := by
  obtain ⟨B,k,hB,_,h⟩ := hw 40 (by norm_num)
  obtain ⟨K,j,hK,_,h'⟩ := hm.1 2 1 (by norm_num) one_pos
  let A := K + K*B^(1/2 : ℝ)
  have ha : 0 < A := by unfold A; positivity
  have ht := ((gap_cap hb (show b < b+1 by linarith)).and
    (cap_budget (show 0 < b+1 by linarith))).and
    ((eventually_ge_atTop k).and ((eventually_ge_atTop j).and (eventually_ge_atTop 1)))
  obtain ⟨m,hm'⟩ := eventually_atTop.1 ht
  refine ⟨A,max m 1,ha,le_max_right _ _,?_⟩
  intro Ω _ P _ N hN d hn hd
  obtain ⟨⟨hL,h0,hD⟩,hk,hj,h1⟩ := hm' d.n ((le_max_left _ _).trans hn)
  have hn' : 0 < d.n := zero_lt_one.trans_le h1
  have hμ := law hl hN hd
  obtain ⟨E,he,hbad,hgood⟩ := h Ω P N hN d hk hd
  obtain ⟨_,htot⟩ := h' Ω P N hN d hj hd
  refine ⟨hμ.finite,(hμ.total htot).trans (ENNReal.ofReal_le_ofReal ?_),
    univ ×ˢ E,?_,domination hN hl hd he hgood hL h0 hD⟩
  · rw [Real.rpow_one]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hn'.le
  · rw [show (univ ×ˢ E : Set (Cut × Ω))ᶜ = univ ×ˢ Eᶜ by ext; simp]
    refine (hμ.clock he.compl htot).trans (ENNReal.ofReal_le_ofReal ?_)
    calc _ ≤ K * d.n^(1 : ℝ) * (B*d.n^(-40 : ℝ))^(1/2 : ℝ) := by gcongr
         _ ≤ _ := by
           rw [clock_cost (j := 40) hn' hB, show (1:ℝ)-40/2 = -19 by norm_num]
           exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hK.le) (by positivity)

lemma lift (hl : AnchorVacancyLaws.{u}) (hw : WitnessBound.{u} S 4 (1/4) C b)
    (hm : MassBound.{u} S 4 (1/4) b) (hb : 0 < b) (hz : ζ ≤ 1) :
    Lift.{u} S ρ ζ := by
  obtain ⟨A,n,hA,hn,h⟩ := prepare hl hw hm hb
  intro K hk
  refine ⟨max (A+3*K) (2*A^2+9*K),n,by positivity,hn,?_⟩
  intro Ω _ P _ N hN d hn' hd
  have hs := h Ω P N hN d hn' hd.1
  have h1 := hd.1.1
  have h0 := zero_lt_one.trans_le h1
  constructor
  · intro F hf
    refine (Split.single hs hf.1).trans ((add_le_add le_rfl
      (mul_le_mul_right (raw_single hd hz hf) _)).trans ((single_cost h1 hk hA).trans ?_))
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  · intro Ω' _ Q _ M hM l he _ hd' F hf hf' hp
    have hs' := h Ω' Q M hM l (he.symm ▸ hn') hd'.1
    dsimp only [Prepared] at hs'
    rw [he] at hs'
    refine (Split.pair hs hs' hf).trans ((add_le_add le_rfl
      (mul_le_mul_right (raw_double hd hd' hz he hf hf' hp) _)).trans
      ((pair_cost h1 hk hA).trans ?_))
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))

end TetrominoDeposition.Sh.Refill
