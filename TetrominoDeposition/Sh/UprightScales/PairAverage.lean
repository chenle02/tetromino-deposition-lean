/-
Le Chen. T:sh-order, I4a, following SQ1 Q4e. Integrate the common-input variation on a
finite interval. Book, Chapter 20. Adapted from Sh/Scales/PairAverage.lean for the upright bar
(move reward 3/4).
-/
module

public import TetrominoDeposition.Sh.UprightScales.PairCutoff
public import TetrominoDeposition.Sh.UprightScales.PairRound
public import TetrominoDeposition.Sh.UprightScales.PairFallback

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Function Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Sh.UprightScales.Compare

open Graphical
open Cell (initialWindow)

universe u

open TetrominoDeposition.Sh.UprightScales.Path Ages.Diagram

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {T t r s : Time} {v B w C c z σ D h a b : ℝ}
open Speed Ages

variable {g : ℝ → ℝ} {L A f : Time → ℝ} {ν : Measure (Profile ℝ)} {cap : ℝ}

variable {R d K G : ℝ}

lemma shortage (I : Inputs.{u}) (V : Model.{u} g L ν) (H : Clocks P N)
    (ht : Tails.{u} (g 0) T B h C c) (hB : 0 < B) (hc : 0 < c) :
    T*g 0 - Upright.Growth.mean P N T 0 ≤ |tailFactor c C 1| * B := by
  obtain ⟨hi,he,_⟩ := data I V H T 0
  have hj := (integrable_const ((T:ℝ)*g 0)).sub' hi
  have hu := hj.sup (integrable_const (0:ℝ))
  have hl := integral_mono hj hu (fun _ => le_max_left _ _)
  rw [integral_sub (integrable_const _) hi,integral_const,probReal_univ,one_smul,he] at hl
  refine hl.trans (tail_one (C := C) hu.aemeasurable
    (Eventually.of_forall fun _ => le_max_right _ _) hc hB ?_).2
  intro z hz
  refine le_trans (mono_ae ?_) ((ht Ω P N H z hz).2 T le_rfl)
  exact Eventually.of_forall fun _ hω => (lt_max_iff.mp hω).resolve_right
    (not_lt.mpr (mul_nonneg (zero_le_one.trans hz) hB.le))

lemma integrated {n : ℕ} (I : Inputs.{u}) (V : Model.{u} g L ν) (H : Clocks P N)
    (hT : 1 ≤ T) (ht : Tails.{u} (g 0) T B h C c) (hB : 0 < B) (hc : 0 < c)
    (hK : 0 < K) (hd : 0 < d) (hG : 0 < G)
    (hR : Integrable (fun z => delta N T 0 z ^ 2) (ν.prod P) ∧
      (∫ z, delta N T 0 z ^ 2 ∂ν.prod P) ≤ R)
    (hp : CommonTail P N T n (G*B) K d) :
    n * err P N ν T ≤ (2 * |tailFactor c C 1| + 8 * |tailFactor d K 1| * G)*B +
      n*(R + K*lastCost d)/(T:ℝ) := by
  have := V.attains.1
  have hT' : (0:ℝ) < T := by exact_mod_cast zero_lt_one.trans_le hT
  obtain ⟨hi,hj,he,hs,hb⟩ := variation_data I V H T n hR
  have hi' : Integrable (avg ν (excess N T n)) P := hj.integral_prod_right
  have hs' : Integrable (avg ν (squares N T n)) P := hs.integral_prod_right
  have hn (ω) : 0 ≤ avg ν (squares N T n) ω / (T:ℝ) :=
    div_nonneg (integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) hT'.le
  have hl := truncated hi' (hs'.div_const (T:ℝ)) (Eventually.of_forall hn)
    (show 0 ≤ (n:ℝ)*T by positivity) (order_one hT) hK hd
    (show 0 < 4*(G*B) by positivity) (avg_fallback I V H hT' hi hs) (by
      intro j hj' hle
      refine le_trans (mono_ae ?_) (hp j hj' ((Nat.cast_le.mpr hle).trans
        (Nat.floor_le (Real.rpow_nonneg T.coe_nonneg _))))
      filter_upwards [avg_common I V H hj] with ω hu hω hf
      exact not_lt_of_ge ((hu _ hf).trans_eq (by ring : 4*((j:ℝ)*(G*B)) = j*(4*(G*B)))) hω)
  rw [avg_eq hj,he,integral_div,avg_eq hs] at hl
  have hx : K * Real.exp (-(d*⌊order T⌋₊)) * ((n:ℝ)*T) ≤ n*(K*lastCost d)/(T:ℝ) := by
    rw [le_div_iff₀ hT']
    linarith only [mul_le_mul_of_nonneg_left (last_tail hd hT) (show 0 ≤ (n:ℝ)*K by positivity)]
  rw [mul_add (n:ℝ),add_div]
  linarith only [hl,hx,div_le_div_of_nonneg_right hb hT'.le,shortage I V H ht hB hc]

end TetrominoDeposition.Sh.UprightScales.Compare
