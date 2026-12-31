/-
Le Chen. E:tt-coarse-phi, the cost of a path of small velocity. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Tilted.CoarseScale
public import TetrominoDeposition.Shells.Tilted.Compact

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace TetrominoDeposition.Shells.Tilted

open Cell (AxisZ)
open Variables (Scales)
open Diameter TetrominoDeposition.Shells.Dual

universe u

lemma dyadic_tail (n : ℕ) :
    (∑ j ∈ Finset.range n, (2:ℝ)^j*Real.exp (-(2:ℝ)^j)) ≤ 4 := by
  have h : ∀ j : ℕ, (2:ℝ)^j*Real.exp (-(2:ℝ)^j) ≤ 2*(1/2)^j := fun j => by
    have hx : (0:ℝ) < 2^j := by positivity
    have he := Real.quadratic_le_exp_of_nonneg hx.le
    rw [Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _),one_div,inv_pow]
    calc (2:ℝ)^j = 2*((2:ℝ)^j)⁻¹*((2^j)^2/2) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  refine (Finset.sum_le_sum fun j _ => h j).trans ?_
  rw [← Finset.mul_sum]
  have := sum_geometric_two_le n
  linarith

/-- The two cases of the dyadic choice, with the penalty of `path_sum`. -/
lemma coarse_pay {K τ C B b x M y φ u c d w : ℝ} (hK : 0 < K) (hτ : 0 < τ) (hC : 1 ≤ C)
    (hb : 0 < b) (hbB : b ≤ B) (hM : 1 ≤ M) (hy : 1 ≤ y) (hu : 0 < u) (hw : w = x*u)
    (hx : 0 < x) (hφ : φ*x ≤ C*b) (hd : 0 ≤ d)
    (hcase : (M = 1 ∧ b = B) ∨ 4*(K+1)*u ≤ d/(M*x))
    (h : d/(4*w) - (K*M+y/τ) ≤ c/b) :
    C⁻¹*(M*x*φ) - (K+τ⁻¹+1)*B*y ≤ c := by
  have hB := hb.trans_le hbB
  have hC₀ : 0 < C := by linarith
  have h₁ : (d/(4*w) - (K*M+y/τ))*b ≤ c := (le_div_iff₀ hb).mp h
  have h₂ : C⁻¹*(M*x*φ) ≤ M*b := by
    rw [inv_mul_le_iff₀ hC₀]
    calc M*x*φ = M*(φ*x) := by ring
      _ ≤ M*(C*b) := mul_le_mul_of_nonneg_left hφ (by linarith)
      _ = _ := by ring
  have h₃ : y/τ*b ≤ τ⁻¹*B*y := by
    calc y/τ*b = τ⁻¹*y*b := by ring
      _ ≤ τ⁻¹*y*B := mul_le_mul_of_nonneg_left hbB (by positivity)
      _ = _ := by ring
  rcases hcase with ⟨rfl,rfl⟩|hcase
  · have h₄ : 0 ≤ d/(4*w) := by rw [hw]; positivity
    have h₅ : 0 ≤ d/(4*w)*b := mul_nonneg h₄ hb.le
    have h₆ : (K+1)*b ≤ (K+1)*b*y := le_mul_of_one_le_right (by positivity) hy
    nlinarith
  · have h₄ : (K+1)*M ≤ d/(4*w) := by
      have hMx : 0 < M*x := by positivity
      rw [le_div_iff₀ hMx] at hcase
      rw [hw,le_div_iff₀ (by positivity)]
      linarith
    have h₅ := mul_le_mul_of_nonneg_right h₄ hb.le
    have h₆ : 0 ≤ (K+1)*B*y := by positivity
    nlinarith

variable {S : Scales} {v : ℝ → ℝ}

/-- E:tt-coarse-phi for starts in a fixed multiple of the width W_t. The dual is even,
so |d| takes the place of d. The first clause makes `phi` a true supremum. -/
lemma coarse (hS : Standing S v) {τ C₁ t₁ : ℝ} (hτ : 0 < τ) (hC₀ : 0 < C₁) (ht₁ : S.t₀ ≤ t₁)
    {D : ℝ} (hD : 0 ≤ D) :
    ∃ q₀ c C T : ℝ, 0 < q₀ ∧ 0 < c ∧ 0 < C ∧ S.t₀ ≤ T ∧
      (∀ q, 0 ≤ q → q ≤ q₀ → BddAbove (values v q)) ∧
      ∀ {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω}
      [IsProbabilityMeasure P] {f : Ω → AxisZ}, Measurable f → ClockLaw (P.map f) →
      (∀ᵐ ω ∂P, Cutting (f ω)) → BinsWith τ C₁ t₁ P f S (v 0) →
      ∀ t a z y : ℝ, T ≤ t → 1 ≤ y →
      P.real {ω | ¬ ∀ q : History, panel a t (f ω) q → |(q.start:ℝ)-z| ≤ D*S.W t →
        |(q.displacement:ℝ)| ≤ q₀*t →
          c*(t*phi v (|(q.displacement:ℝ)|/t)) - C*S.B t*y ≤ q.cost (v 0)} ≤
        C*Real.exp (-y) := by
  obtain ⟨K,hK,hs⟩ := path_sum.{u} (t₁ := t₁) hτ hC₀
  obtain ⟨q₀,C',T,hq₀,hC',hT,hT₁,hj⟩ := dual_choice hS t₁ (4*(K+1))
  have hP := hS.physical
  have hT₀ : 0 < T := hP.t₀_pos.trans_le hT
  let C := max (K+τ⁻¹+1) (4*(2*D+2))
  have hC : 0 < C := lt_max_of_lt_left (by positivity)
  refine ⟨q₀,(max C' 1)⁻¹,C,T,hq₀,by positivity,hC,hT,?_,?_⟩
  · intro q hq hq'
    obtain ⟨-,-,h,-⟩ := hj T le_rfl q hq hq'
    exact h
  intro Ω _ P _ f hf hc hcut hb t a z y ht hy
  have ht₀ : 0 < t := hT₀.trans_le ht
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (t/T) (by norm_num : (1:ℝ) < 2)
  let I : ℕ → Finset ℤ := fun j => nearBins z (D*S.W t) (S.W (t/2^j))
  let E : ℕ → Set Ω := fun j => {ω | T ≤ t/2^j ∧
    ¬ ∀ p : ℕ → History, (∀ i : ℕ, i < 2^j → panel (a+i*(t/2^j)) (t/2^j) (f ω) (p i)) →
      (∀ i : ℕ, i+1 < 2^j → (p i).finish = (p (i+1)).start) →
      ⌊((p 0).start:ℝ)/S.W (t/2^j)⌋ ∈ I j →
      (∑ i ∈ Finset.range (2^j), |((p i).displacement:ℝ)|/(4*S.W (t/2^j))) -
          (K*(2^j:ℕ) + y/τ) ≤
        ∑ i ∈ Finset.range (2^j), (p i).cost (v 0)/S.B (t/2^j)}
  have hE : ∀ j, P.real (E j) ≤ (2*D+2)*Real.exp (-y)*((2:ℝ)^j*Real.exp (-(2:ℝ)^j)) := by
    intro j
    by_cases hr : T ≤ t/2^j
    · have hr₀ : 0 < t/2^j := hT₀.trans_le hr
      have h2 : (1:ℝ) ≤ 2^j := one_le_pow₀ (by norm_num)
      have hW := hP.W_pos hr₀
      have h₁ : S.W t ≤ 2^j*S.W (t/2^j) := by
        have := hP.upperWidth (hT.trans hr) (div_le_self ht₀.le h2)
        rwa [div_div_cancel₀ ht₀.ne'] at this
      have h₂ : D*S.W t/S.W (t/2^j) ≤ D*2^j := by
        rw [div_le_iff₀ hW,mul_assoc]
        exact mul_le_mul_of_nonneg_left h₁ hD
      have h₃ : ((I j).card:ℝ) ≤ (2*D+2)*2^j :=
        (near_card hW (mul_nonneg hD (hP.W_pos ht₀).le)).trans (by nlinarith)
      have h₄ := hs hf hc hP ht₁ hb (t/2^j) (hT₁.trans hr) a (2^j) (I j) y
      refine le_trans (measureReal_mono fun ω hω => hω.2) (h₄.trans ?_)
      refine (mul_le_mul_of_nonneg_right h₃ (Real.exp_pos _).le).trans (le_of_eq ?_)
      push_cast
      rw [neg_add,Real.exp_add]
      ring
    · have : E j = ∅ := Set.eq_empty_of_forall_notMem fun ω hω => hr hω.1
      rw [this,measureReal_empty]
      positivity
  have hsum : P.real (⋃ j ∈ Finset.range n, E j) ≤ C*Real.exp (-y) := by
    refine (measureReal_biUnion_finset_le _ _).trans ((Finset.sum_le_sum fun j _ => hE j).trans ?_)
    rw [← Finset.mul_sum]
    calc _ ≤ (2*D+2)*Real.exp (-y)*4 :=
          mul_le_mul_of_nonneg_left (dyadic_tail n) (by positivity)
      _ = 4*(2*D+2)*Real.exp (-y) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le
  refine le_trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)) hsum
  filter_upwards [hcut] with ω hω hbad
  by_contra hgood
  refine hbad fun q hq hstart hd => ?_
  obtain ⟨j,hr,-,hφ,hcase⟩ := hj t ht (|(q.displacement:ℝ)|/t) (by positivity)
    ((div_le_iff₀ ht₀).mpr hd)
  have hr₀ : 0 < t/2^j := hT₀.trans_le hr
  have h2 : (1:ℝ) ≤ 2^j := one_le_pow₀ (by norm_num)
  have hjn : j < n := by
    by_contra hnj
    have h₁ : (2:ℝ)^n ≤ 2^j := pow_le_pow_right₀ (by norm_num) (not_lt.mp hnj)
    have h₂ : T*2^j ≤ t := (le_div_iff₀ (by positivity)).mp hr
    have h₃ := (div_lt_iff₀ hT₀).mp hn
    nlinarith
  have hmem : ω ∉ E j := fun h => hgood (mem_biUnion (Finset.mem_coe.mpr (Finset.mem_range.mpr hjn)) h)
  have hall := not_not.mp fun h => hmem ⟨hr,h⟩
  have he : ((2^j:ℕ):ℝ)*(t/2^j) = t := by push_cast; field_simp
  have hq' : panel a ((2^j:ℕ)*(t/2^j)) (f ω) q := by rwa [he]
  obtain ⟨h₁,h₂,h₀,h₃,h₄⟩ := cut_path hω hr₀ (by positivity) hq' (v 0)
  have h := hall _ h₁ h₂ (by rw [h₀]; exact near_mem (hP.W_pos hr₀) hstart)
  rw [← Finset.sum_div,← Finset.sum_div,h₃] at h
  have h' : |(q.displacement:ℝ)|/(4*S.W (t/2^j)) - (K*2^j+y/τ) ≤ q.cost (v 0)/S.B (t/2^j) := by
    refine le_trans ?_ (by push_cast at h; exact h)
    exact sub_le_sub_right (div_le_div_of_nonneg_right h₄
      (mul_pos (by norm_num) (hP.W_pos hr₀)).le) _
  have hpay := coarse_pay (B := S.B t) hK hτ (le_max_right C' 1) (hP.pos _ hr₀)
    (hS.B_mono hr₀ (div_le_self ht₀.le h2)) h2 hy (hS.u_pos hr₀)
    (Standing.W_eq_mul hr₀) hr₀
    (hφ.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (hP.pos _ hr₀).le))
    (abs_nonneg _) ?_ h'
  · have e : (2:ℝ)^j*(t/2^j) = t := by field_simp
    rw [e] at hpay
    refine le_trans (sub_le_sub_left ?_ _) hpay
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (hP.pos t ht₀).le) (by linarith)
  · rcases hcase with rfl|hcase
    · left; simp
    · right
      rwa [show (2:ℝ)^j*(t/2^j) = t by field_simp]

end TetrominoDeposition.Shells.Tilted
