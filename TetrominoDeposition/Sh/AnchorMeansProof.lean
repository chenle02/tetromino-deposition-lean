/- Le Chen. T:sh-order. -/
module

public import TetrominoDeposition.Sh.AnchorLegs
public import TetrominoDeposition.Cell.PoissonAverage

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Sh.Anchor

open Graphical Cell

variable {n : Counts} {ρ u v : ℝ} {w : Window} {x y z i : ℤ} {side : EndFixed}
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {N : Ω → Counts}

lemma score_int (hρ : ρ ∈ Ioc (0 : ℝ) 1) (h : Clocks P N) (z : ℤ) (w : Window)
    (side : EndFixed) (u : ℝ) : Integrable (fun ω => score ρ (N ω) full z w side u) P := by
  obtain ⟨C,-,hC⟩ := anchorMoments.1 1 (span w)
  have := ((hC ρ hρ _ P N h w le_rfl).1 z side u).1
  rw [ENNReal.coe_one] at this
  exact memLp_one_iff_integrable.mp this

lemma score_nonneg (hρ : ρ ∈ Ioc (0 : ℝ) 1) (h : Clocks P N) (z : ℤ) (w : Window)
    (side : EndFixed) (u : ℝ) : ∀ᵐ ω ∂P, 0 ≤ score ρ (N ω) full z w side u :=
  (search_event h).mono fun _ e => (score_range (unit_mem hρ) e.1 e.2).1

lemma mean_site (hρ : ρ ∈ Ioc (0 : ℝ) 1) (h : Clocks P N) (side : EndFixed) (z : ℤ) (t : Time)
    (u : ℝ) : fieldMean ρ P N side z t u = fieldMean ρ P N side 0 t u := by
  have := (score_move hρ h z 0 t side u).integral_eq
  rwa [start_window] at this

lemma mean_nonneg (hρ : ρ ∈ Ioc (0 : ℝ) 1) (h : Clocks P N) (side : EndFixed) (z : ℤ) (t : Time)
    (u : ℝ) : 0 ≤ fieldMean ρ P N side z t u :=
  integral_nonneg_of_ae (score_nonneg hρ h z _ side u)

lemma mean_ofReal (hρ : ρ ∈ Ioc (0 : ℝ) 1) (h : Clocks P N) (side : EndFixed) (z : ℤ) (t : Time)
    (u : ℝ) : ENNReal.ofReal (fieldMean ρ P N side z t u) =
      ∫⁻ ω, ENNReal.ofReal (score ρ (N ω) full z (initialWindow t) side u) ∂P :=
  ofReal_integral_eq_lintegral_ofReal (score_int hρ h _ _ _ _) (score_nonneg hρ h _ _ _ _)

/-- The mean score is superadditive. -/
lemma mean_add (hρ : ρ ∈ Ioc (0 : ℝ) 1) (h : Clocks P N) (side : EndFixed) (z : ℤ) (a b : Time)
    (u : ℝ) : fieldMean ρ P N side z a u + fieldMean ρ P N side z b u ≤
      fieldMean ρ P N side z (a+b) u := by
  obtain ⟨X,Y,A,F,G,hX,hY,hi,hA,hF,hG,hc,hle,lF,lG⟩ := two_legs hρ h side z u a b
  have pF := lF.symm.ae_mem_snd measurableSet_Ici (score_nonneg hρ h 0 (initialWindow a) side u)
  have pG := ae_all_iff.mpr fun i =>
    (lG i).symm.ae_mem_snd measurableSet_Ici (score_nonneg hρ h 0 (initialWindow b) side u)
  have eG (i : ℤ) : ∫⁻ ω, ENNReal.ofReal (G i (Y ω)) ∂P =
      ENNReal.ofReal (fieldMean ρ P N side 0 b u) :=
    ((lG i).comp ENNReal.measurable_ofReal).lintegral_eq.trans (mean_ofReal hρ h _ _ _ _).symm
  have eF : ∫⁻ ω, ENNReal.ofReal (F (X ω)) ∂P = ENNReal.ofReal (fieldMean ρ P N side 0 a u) :=
    (lF.comp ENNReal.measurable_ofReal).lintegral_eq.trans (mean_ofReal hρ h _ _ _ _).symm
  have key := choice_add hX hY hi hA hc (K := fun c => ENNReal.ofReal (F c)) hF.ennreal_ofReal
    (V := fun i c => ENNReal.ofReal (G i c)) (fun i => (hG i).ennreal_ofReal) eG
    (W := fun ω => ENNReal.ofReal (score ρ (N ω) full z (initialWindow (a+b)) side u)) (by
      filter_upwards [hle,pF,pG] with ω h₁ h₂ h₃ i hω
      rw [← ENNReal.ofReal_add h₂ (h₃ i)]
      exact ENNReal.ofReal_le_ofReal (h₁ i hω))
  rw [eF,← mean_ofReal hρ h,← ENNReal.ofReal_add (mean_nonneg hρ h _ _ _ _)
    (mean_nonneg hρ h _ _ _ _)] at key
  rw [mean_site hρ h side z a,mean_site hρ h side z b]
  exact (ENNReal.ofReal_le_ofReal_iff (mean_nonneg hρ h _ _ _ _)).mp key

lemma slope_combo (side : EndFixed) (a b u v : ℝ) :
    slope side (a*u+b*v) = a*slope side u + b*slope side v := by
  cases side <;> simp only [slope]
  ring

/-- The score is convex in the tilt. -/
lemma score_convex (hρ : ρ ∈ Icc (0 : ℝ) 1) (hn : good n) (he : exactDepth n) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    score ρ n full z w side (a*u+b*v) ≤
      a * score ρ n full z w side u + b * score ρ n full z w side v := by
  obtain ⟨i,hi,e⟩ := (score_attained (z:=z) (w:=w) (side:=side) (u:=a*u+b*v) hρ hn he).1
  have h₁ := mul_le_mul_of_nonneg_left
    ((score_attained (z:=z) (w:=w) (side:=side) (u:=u) hρ hn he).2 i hi).1 ha
  have h₂ := mul_le_mul_of_nonneg_left
    ((score_attained (z:=z) (w:=w) (side:=side) (u:=v) hρ hn he).2 i hi).1 hb
  rw [e,slope_combo]
  calc
    _ = a * (fan ρ n w z side i + slope side u * i) +
        b * (fan ρ n w z side i + slope side v * i) := by
      linear_combination (-(fan ρ n w z side i)) * hab
    _ ≤ _ := add_le_add h₁ h₂

lemma mean_even (hρ : ρ ∈ Ioc (0 : ℝ) 1) (h : Clocks P N) (side : EndFixed) (z : ℤ) (t : Time)
    (u : ℝ) : fieldMean ρ P N side z t (-u) = fieldMean ρ P N side z t u := by
  have m : Measurable fun X : AnchorField => (X 0 (initialWindow t)).2 side u :=
    measurable_id.eval.eval.snd.eval.eval
  have := ((anchorLaws ρ hρ _ P N h).2.2.1.comp m).integral_eq
  rw [mean_site hρ h side z t,mean_site hρ h side z t]
  simp only [comp_def,reflectField,neg_zero,anchorField] at this
  exact this

/-- One extreme reach bounds the change of the score between two tilts. -/
lemma score_change (hρ : ρ ∈ Icc (0 : ℝ) 1) (hn : good n) (he : exactDepth n) :
    score ρ n full z w side u - score ρ n full z w side v ≤ |u-v| *
      (if 0 ≤ slope side (u-v) then (reachRight ρ side n w z : ℝ) else reachLeft ρ side n w z) := by
  obtain ⟨i,hi,e⟩ := (score_attained (z:=z) (w:=w) (side:=side) (u:=u) hρ hn he).1
  have h₂ := ((score_attained (z:=z) (w:=w) (side:=side) (u:=v) hρ hn he).2 i hi).1
  have hm : i ∈ anchorReach ρ side n w z := (pair_path hρ).mpr hi
  rw [reach_icc hn he,mem_Icc] at hm
  have h₃ : -(reachLeft ρ side n w z : ℝ) ≤ i := by exact_mod_cast hm.1
  have h₄ : (i : ℝ) ≤ reachRight ρ side n w z := by exact_mod_cast hm.2
  have hs : slope side (u-v) = slope side u - slope side v := by
    cases side <;> simp only [slope]
    ring
  have ha : |slope side (u-v)| = |u-v| := by cases side <;> simp [slope,abs_sub_comm]
  have hk : score ρ n full z w side u - score ρ n full z w side v ≤ slope side (u-v) * i := by
    rw [e,hs]
    linarith
  refine hk.trans ?_
  rw [← ha]
  split
  · next h0 =>
    rw [abs_of_nonneg h0]
    exact mul_le_mul_of_nonneg_left h₄ h0
  · next h0 =>
    rw [abs_of_neg (not_le.mp h0)]
    nlinarith

lemma reach_mean (hρ : ρ ∈ Ioc (0 : ℝ) 1) (h : Clocks P N) (side : EndFixed) (z : ℤ) (t : Time) :
    (Integrable (fun ω => (reachRight ρ side (N ω) (initialWindow t) z : ℝ)) P ∧
      ∫ ω, (reachRight ρ side (N ω) (initialWindow t) z : ℝ) ∂P = t) ∧
    Integrable (fun ω => (reachLeft ρ side (N ω) (initialWindow t) z : ℝ)) P ∧
      ∫ ω, (reachLeft ρ side (N ω) (initialWindow t) z : ℝ) ∂P = t := by
  obtain ⟨h₁,h₂⟩ := (anchorReaches ρ hρ).2 _ P N h side (initialWindow t) z
  have e : span (initialWindow t) = t := tsub_zero t
  rw [e] at h₁ h₂
  exact ⟨poisson_average h₁,poisson_average h₂⟩

lemma mean_change (hρ : ρ ∈ Ioc (0 : ℝ) 1) (h : Clocks P N) (side : EndFixed) (z : ℤ) (t : Time)
    (u v : ℝ) : fieldMean ρ P N side z t u - fieldMean ρ P N side z t v ≤ t * |u-v| := by
  have hu := score_int hρ h z (initialWindow t) side u
  have hv := score_int hρ h z (initialWindow t) side v
  obtain ⟨⟨h₁,e₁⟩,h₂,e₂⟩ := reach_mean hρ h side z t
  have hp := (search_event h).mono fun ω e =>
    score_change (z:=z) (w:=initialWindow t) (side:=side) (u:=u) (v:=v) (unit_mem hρ) e.1 e.2
  unfold fieldMean
  rw [← integral_sub hu hv]
  by_cases h0 : 0 ≤ slope side (u-v)
  · simp only [h0,ite_true] at hp
    refine (integral_mono_ae (hu.sub hv) (h₁.const_mul _) hp).trans_eq ?_
    rw [integral_const_mul,e₁,mul_comm]
  · simp only [h0,ite_false] at hp
    refine (integral_mono_ae (hu.sub hv) (h₂.const_mul _) hp).trans_eq ?_
    rw [integral_const_mul,e₂,mul_comm]

lemma mean_convex (hρ : ρ ∈ Ioc (0 : ℝ) 1) (h : Clocks P N) (side : EndFixed) (z : ℤ)
    (t : Time) : ConvexOn ℝ univ (fieldMean ρ P N side z t) := by
  refine ⟨convex_univ,fun u _ v _ a b ha hb hab => ?_⟩
  have hu := score_int hρ h z (initialWindow t) side u
  have hv := score_int hρ h z (initialWindow t) side v
  simp only [smul_eq_mul]
  unfold fieldMean
  rw [← integral_const_mul,← integral_const_mul,
    ← integral_add (hu.const_mul a) (hv.const_mul b)]
  exact integral_mono_ae (score_int hρ h _ _ _ _) ((hu.const_mul a).add (hv.const_mul b))
    ((search_event h).mono fun ω e => score_convex (unit_mem hρ) e.1 e.2 ha hb hab)

theorem anchorMeans.{v} : AnchorMeans.{v} := by
  intro ρ hρ S _ P _ N h side z m
  refine ⟨mean_add hρ h side z,fun t => ⟨mean_convex hρ h side z t,mean_even hρ h side z t,
    fun u v => abs_sub_le_iff.mpr ⟨mean_change hρ h side z t u v,?_⟩⟩⟩
  rw [abs_sub_comm u v]
  exact mean_change hρ h side z t v u

end TetrominoDeposition.Sh.Anchor
