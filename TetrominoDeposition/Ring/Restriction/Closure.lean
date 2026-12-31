/-
Le Chen. Restricting the search for the height to a window. Book, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.Restriction.Events
public import TetrominoDeposition.Ring.Restriction.Holder
public import TetrominoDeposition.Ring.Restriction.Rates
public import TetrominoDeposition.Ring.Restriction.Reader
public import TetrominoDeposition.Ring.ConditionalReturn.Closure
public import TetrominoDeposition.Ring.ConditionalExit.Closure

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace TetrominoDeposition.Ring

open Graphical Lift Confined Returns Restriction

attribute [local instance] Lift.wordSpace Lift.wordSingleton

/-- Powers of j: a constant times j^{-q} is below the same constant times
j^{-a} when q ≥ a and j ≥ 1. -/
private lemma rpow_mono_exp {j a q : ℝ} (hj : 1 ≤ j) (haq : a ≤ q) : j^(-q) ≤ j^(-a) :=
  Real.rpow_le_rpow_of_exponent_le hj (neg_le_neg haq)

/-- For j < d₀, the trivial bound 1 is below d₀^a j^{-a}. -/
private lemma one_le_small {j d a : ℝ} (hj : 0 < j) (hjd : j ≤ d) (ha : 0 ≤ a) :
    1 ≤ d^a * j^(-a) := by
  rw [Real.rpow_neg hj.le, ← div_eq_mul_inv, one_le_div (Real.rpow_pos_of_pos hj a)]
  exact Real.rpow_le_rpow hj.le hjd ha

/-- The probability of a change: exit or a low confined return (Markov on at the moment q ≥ 8N);
below d₀ the bound 1 is used. -/
theorem restriction.{u} : Restriction.{u} := by
  intro α ha
  obtain ⟨exist,ret⟩ := conditionalReturn.{u} α ha
  refine ⟨exist,?_⟩
  intro B t₀ a R A c hr hA hc C p hC hp N hN
  obtain ⟨c₀,c₁,C₁,d₀,hc₀,hc₁,hC₁,hd₀,hexit⟩ := (conditionalExit.{u}.2 α ha).2 B t₀ a R A c hr hA hc
  set q : ℝ := max 1 (8*N) with hq
  have hq1 : (1:ℝ) ≤ q := le_max_left _ _
  have hqN : 8*N ≤ q := le_max_right _ _
  obtain ⟨Kq,hKq,retq⟩ := ret B t₀ a R A c hr hA hc C p q hC hp hq1
  obtain ⟨K8,hK8,ret8⟩ := ret B t₀ a R A c hr hA hc C p 8 hC hp (by norm_num)
  obtain ⟨Ce,hCe,hexp⟩ := exp_le_rpow (8*N) hc₁
  set A' : ℝ := max (d₀^(8*N)) (C₁*Ce + (Kq/c₀)^q) with hA'def
  have hA' : 0 < A' :=
    lt_of_lt_of_le (Real.rpow_pos_of_pos (by linarith) _) (le_max_left _ _)
  refine ⟨K8 * A'^((1:ℝ)/8),mul_pos hK8 (Real.rpow_pos_of_pos hA' _),?_⟩
  intro Ω _ P _ N' M hm v hpen hjoin L _ hL t u htu s b hs hw x j hj w H Hj
  have hb : 0 < b := hr.2.2.2.1 s hs
  have hj1 : (1:ℝ) ≤ j := by exact_mod_cast hj
  have hj0 : (0:ℝ) < j := zero_lt_one.trans_le hj1
  have fits : ∀ ω, Fits (w (N' ω) (M ω)) := fun ω => window_fits hL _ _ t u
  have e8 : ENNReal.ofReal 8 = 8 := by norm_num
  obtain ⟨-,-,mH,iX8,iY8,b8⟩ := ret8 Ω P N' M hm hpen hjoin L hL t u htu hs hw x
  obtain ⟨-,-,-,iXq,-,bq⟩ := retq Ω P N' M hm hpen hjoin L hL t u htu hs hw x
  rw [e8] at iX8 iY8 b8
  -- the window objects
  let Q := fun ω => ((sSup (confinedWeights (w (N' ω) (M ω)) x (b^2/16)) : ℤ) : ℝ)
  let X := fun ω => max (v*s - Q ω) 0
  let Y := fun ω => H ω - v*s
  let D := fun ω => H ω - Hj ω
  let test : Visit := (exitStarts (x:ℝ) (b^2), (x:ℝ), j*b^2)
  let G := {ω | wins (some test) 0 0 (v*s - c₀*j*b) (w (N' ω) (M ω))}
  let Low := {ω | c₀*j*b ≤ X ω}
  have sp := fun ω => change_split (fits ω) x hj b (v*s) (c₀*j*b)
  have mHj : Measurable Hj :=
    (measurable_from_top (f := fun W : List (Letter L) => Restriction.height W x (b^2) j)).comp
      (slice_meas L hm t u)
  have hle : ∀ ω, Hj ω ≤ H ω := fun ω => (sp ω).1
  have hX : ∀ ω, 0 ≤ X ω := fun ω => le_max_right _ _
  have hE : ∀ ω, D ω ≠ 0 → ω ∈ G ∪ Low := by
    intro ω hd
    have hlt : Hj ω < H ω := lt_of_le_of_ne (hle ω) fun h => hd (by simp [D, h])
    exact (sp ω).2.2 hlt
  have hDle : ∀ ω, D ω ≤ |Y ω| + X ω := fun ω => (sp ω).2.1
  obtain ⟨iD,lD⟩ := fourth_norm (mH.sub mHj) (fun ω => sub_nonneg.mpr (hle ω)) hDle hX hE iX8 iY8
  -- the probability of a change
  have hPE : P.real (G ∪ Low) ≤ A' * (j:ℝ)^(-(8*N)) := by
    have hjN : (0:ℝ) ≤ (j:ℝ)^(-(8*N)) := by positivity
    by_cases hjd : (j:ℝ) < d₀
    · calc P.real (G ∪ Low) ≤ 1 := measureReal_le_one
        _ ≤ d₀^(8*N) * (j:ℝ)^(-(8*N)) := one_le_small hj0 hjd.le (by linarith)
        _ ≤ A' * (j:ℝ)^(-(8*N)) := mul_le_mul_of_nonneg_right (le_max_left _ _) hjN
    push Not at hjd
    have hcoe : ((u - t : Time) : ℝ) = s := NNReal.coe_sub htu
    obtain ⟨-,hF,hring⟩ := hexit Ω P N' M hm hpen (u - t) (by rw [hcoe]; exact hs) (x:ℝ) j hjd
    obtain ⟨-,hG⟩ := hring L hL
    simp only [hcoe] at hF hG
    have hGw := exit_window (L := L) hm htu test (v*s - c₀*j*b)
    have pG : P.real G ≤ C₁ * (Ce * (j:ℝ)^(-(8*N))) :=
      (le_of_eq hGw).trans (hG.trans (hF.trans
        (mul_le_mul_of_nonneg_left (hexp j hj1) hC₁.le)))
    have hε : 0 < c₀*j*b := by positivity
    have lX : lpNorm X (ENNReal.ofReal q) P ≤ Kq*b :=
      le_trans (le_add_of_nonneg_right ENNReal.toReal_nonneg) bq
    have pL : P.real Low ≤ (Kq/c₀)^q * (j:ℝ)^(-(8*N)) := by
      refine (markov_real hX hq1 iXq hε).trans ?_
      have e : Kq*b/(c₀*j*b) = Kq/c₀ * (j:ℝ)⁻¹ := by field_simp
      calc (lpNorm X (ENNReal.ofReal q) P / (c₀*j*b))^q ≤ (Kq*b/(c₀*j*b))^q :=
            Real.rpow_le_rpow (div_nonneg ENNReal.toReal_nonneg hε.le)
              (div_le_div_of_nonneg_right lX hε.le) (by linarith)
        _ = (Kq/c₀)^q * (j:ℝ)^(-q) := by
            rw [e, Real.mul_rpow (by positivity) (by positivity), Real.inv_rpow hj0.le,
              Real.rpow_neg hj0.le]
        _ ≤ (Kq/c₀)^q * (j:ℝ)^(-(8*N)) :=
            mul_le_mul_of_nonneg_left (rpow_mono_exp hj1 hqN) (by positivity)
    calc P.real (G ∪ Low) ≤ P.real G + P.real Low := measureReal_union_le _ _
      _ ≤ (C₁*Ce + (Kq/c₀)^q) * (j:ℝ)^(-(8*N)) := by nlinarith
      _ ≤ A' * (j:ℝ)^(-(8*N)) := mul_le_mul_of_nonneg_right (le_max_right _ _) hjN
  refine ⟨hle,mHj,iD,?_,?_⟩
  · have hroot : ((j:ℝ)^(-(8*N)))^((1:ℝ)/8) = (j:ℝ)^(-N) := by
      rw [← Real.rpow_mul hj0.le]
      congr 1
      ring
    calc lpNorm D 4 P ≤ (lpNorm X 8 P + lpNorm Y 8 P) * P.real (G ∪ Low)^((1:ℝ)/8) := lD
      _ ≤ (K8*b) * (A' * (j:ℝ)^(-(8*N)))^((1:ℝ)/8) :=
          mul_le_mul b8 (Real.rpow_le_rpow measureReal_nonneg hPE (by norm_num))
            (by positivity) (by positivity)
      _ = K8 * A'^((1:ℝ)/8) * b * (j:ℝ)^(-N) := by
          rw [Real.mul_rpow hA'.le (by positivity), hroot]
          ring
  · intro hsmall
    let J := Icc ⌈(x:ℝ) - j*b^2⌉ ⌊(x:ℝ) + j*b^2⌋
    refine ⟨reader J t u x,reader_meas J t u x,fun m r hm' => ?_⟩
    exact congrArg sSup (weights_eq hL htu x (window_inj x (by linarith)) m r hm')

end TetrominoDeposition.Ring
