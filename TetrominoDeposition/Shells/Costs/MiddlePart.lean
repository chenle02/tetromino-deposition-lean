/-
Le Chen. The middle part of the connection between two prescribed bins. Book, Chapter 16
(L:tt-bins, upper bound).
-/
module

public import TetrominoDeposition.Shells.Costs.Deviation
public import TetrominoDeposition.Shells.Costs.FilmMean

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set

namespace TetrominoDeposition.Shells.Costs

open Cell.Chord
open Graphical (Counts Time)
open Variables (Scales)

universe u

lemma sum_pattern (g : Bool → ℝ) {k n : ℕ} (hk : k ≤ n) :
    ∑ i : Fin n, g (decide (i.val < k)) = k*g true+(n-k)*g false := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [Fin.sum_univ_eq_sum_range (fun i => g (decide (i < k))),Finset.sum_range_add,
    Finset.sum_congr rfl (g := fun _ => g true) (fun i hi => by
      rw [decide_eq_true (Finset.mem_range.mp hi)]),
    Finset.sum_congr (s₁ := Finset.range j) rfl (g := fun _ => g false) (fun i _ => by
      rw [decide_eq_false (by omega)])]
  simp

/-- A fixed order of the two choices has nearly the mean of the coin. -/
lemma pattern_mean {a : Bool → ℝ} {l A : ℝ} (hl₀ : 0 ≤ l) (hl₁ : l ≤ 1)
    (ha : ∀ i, |a i| ≤ A) (n : ℕ) :
    |∑ i : Fin n, a (decide (i.val < ⌊l*n⌋₊))-n*(l*a true+(1-l)*a false)| ≤ 2*A := by
  have hn : (0:ℝ) ≤ n := Nat.cast_nonneg n
  have hln : 0 ≤ l*n := by positivity
  have hk : ⌊l*n⌋₊ ≤ n := by
    have : (⌊l*n⌋₊:ℝ) ≤ n := (Nat.floor_le hln).trans (mul_le_of_le_one_left hn hl₁)
    exact_mod_cast this
  rw [sum_pattern a hk]
  have h₁ := Nat.floor_le hln
  have h₂ := Nat.lt_floor_add_one (l*n)
  rw [show (⌊l*n⌋₊:ℝ)*a true+(n-⌊l*n⌋₊)*a false-n*(l*a true+(1-l)*a false) =
    (⌊l*n⌋₊-l*n)*(a true-a false) by ring,abs_mul]
  calc _ ≤ 1*(A+A) := mul_le_mul (abs_le.mpr ⟨by linarith,by linarith⟩)
        ((abs_sub _ _).trans (add_le_add (ha true) (ha false))) (abs_nonneg _) zero_le_one
    _ = _ := by ring

/-- Three sums of the choices, with a deterministic order. -/
lemma choices {θ A ε : ℝ} (hθ : 0 < θ) (hA : 0 < A) (hε : 0 < ε) :
    ∃ c n₀ : ℝ, 0 < c ∧ ∀ (ρ : Measure Film) [IsProbabilityMeasure ρ] (X : Bool → Film → ℝ)
      (l : ℝ) (n : ℕ), 0 ≤ l → l ≤ 1 → n₀ ≤ n →
      (∀ i, AEMeasurable (X i) ρ ∧ Integrable (fun f => Real.exp (θ*|X i f|)) ρ ∧
        ∫ f, Real.exp (θ*|X i f|) ∂ρ ≤ A) →
      (Measure.pi fun _ : Fin n => ρ).real
        {ω | ¬ ∑ i : Fin n, X (decide (i.val < ⌊l*n⌋₊)) (ω i) ≤
          n*(l*(∫ f, X true f ∂ρ)+(1-l)*(∫ f, X false f ∂ρ))+2*n*ε} ≤ Real.exp (-(c*n)) := by
  obtain ⟨c,hc,h⟩ := deviation hθ hA hε
  refine ⟨c,2*(A/θ)/ε,hc,fun ρ _ X l n hl₀ hl₁ hn hX => ?_⟩
  let μ : Measure (Fin n → Film) := Measure.pi fun _ => ρ
  let σ : Fin n → Bool := fun i => decide (i.val < ⌊l*n⌋₊)
  let Y : Fin n → (Fin n → Film) → ℝ := fun i ω => X (σ i) (ω i)
  have he : ∀ i : Fin n, MeasurePreserving (fun ω : Fin n → Film => ω i) μ ρ :=
    fun i => measurePreserving_eval (fun _ => ρ) i
  have hI : ∀ (i : Fin n) (g : Film → ℝ), AEStronglyMeasurable g ρ →
      ∫ ω, g (ω i) ∂μ = ∫ f, g f ∂ρ := fun i g hg => by
    rw [← (he i).map_eq]
    refine (integral_map (he i).measurable.aemeasurable ?_).symm
    rwa [(he i).map_eq]
  have hY := h _ μ n Y (iIndepFun_pi fun i => (hX (σ i)).1) fun i =>
    ⟨(hX _).1.comp_quasiMeasurePreserving (he i).quasiMeasurePreserving,
      (he i).integrable_comp_of_integrable (hX _).2.1,
      (hI i _ (hX _).2.1.aestronglyMeasurable).trans_le (hX _).2.2⟩
  have hm : ∀ i, |∫ f, X i f ∂ρ| ≤ A/θ := fun i => by
    have h₁ := mgf_near hθ le_rfl (by positivity) (hX i).1 (hX i).2.1 (hX i).2.2
    refine (abs_integral_le_integral_abs).trans ?_
    rw [le_div_iff₀ hθ,← integral_mul_const]
    refine (integral_mono (h₁.1.abs.mul_const θ) (hX i).2.1 fun f => ?_).trans (hX i).2.2
    change |X i f| * θ ≤ Real.exp (θ*|X i f|)
    linarith [Real.add_one_le_exp (θ*|X i f|)]
  have hp := (abs_le.mp (pattern_mean hl₀ hl₁ hm n)).2
  have hn' := (div_le_iff₀ hε).mp hn
  have hs : ∑ i, (∫ ω, Y i ω ∂μ) =
      ∑ i : Fin n, ∫ f, X (decide (i.val < ⌊l*n⌋₊)) f ∂ρ :=
    Finset.sum_congr rfl fun i _ => hI i _ (hX (σ i)).1.aestronglyMeasurable
  refine (measureReal_mono (fun ω hω => ?_) (measure_ne_top _ _)).trans hY
  change _ ≤ ∑ i, Y i ω
  rw [hs]
  have hω := (not_le.mp hω).le
  change _ ≤ ∑ i, Y i ω at hω
  linarith

/-- L:tt-bins, the middle part. From one site, over n blocks of duration m r, except with
exponentially small probability the clocks have a path of nearly the prescribed displacement
and nearly the least mean cost. The threshold on r does not depend on n. -/
theorem middle {α : unitInterval} (hα : 0 < (α:ℝ)) {S : Scales} {v : ℝ → ℝ}
    (hv : Cell.CommonVelocityOn.{u} α v) (hS : S.Physical v)
    (hF : Cell.FixedTailBounds.{u} α v S.B) (hM : Tilted.MeanLimit.{u} α S v)
    {Q ξ : ℝ} (hQ : 0 ≤ Q) (hξ : 0 < ξ) :
    ∃ (m : ℕ) (c n₀ r₀ : ℝ), 1 ≤ m ∧ 0 < c ∧ S.t₀ ≤ r₀ ∧
      ∀ (ρ : Measure Film) [IsProbabilityMeasure ρ], MarkedClocks α ρ frames flags →
        ∀ (r : Time) (q U : ℝ) (n : ℕ), r₀ ≤ r → |q| ≤ Q*S.u r →
          U ∈ upperBounds (Dual.values v q) → n₀ ≤ n → 1 ≤ n →
          ρ.real {f | ¬ ∃ (d : ℤ) (c' : ℝ), |(d:ℝ)-n*(m*r)*q| ≤ ξ*(n*m)*S.W r ∧
            c' ≤ n*(m*r)*U+ξ*(n*m)*S.B r ∧ Stacked (v 0) (m*r) n f 0 d c'} ≤
              3*Real.exp (-(c*n)) := by
  obtain ⟨m,θ,A,r₀,hm,hθ,hA,hr₀,h⟩ := film_mean.{u} hα hv hS hF hM hQ
    (by positivity : 0 < ξ/3)
  obtain ⟨c,n₀,hc,hch⟩ := choices hθ hA (by positivity : 0 < ξ/3)
  refine ⟨m,c,n₀,r₀,hm,hc,hr₀,fun ρ _ hρ r q U n hr hq hU hn hn₁ => ?_⟩
  obtain ⟨l,d,C,hl₀,hl₁,hd,h₁,h₂⟩ := h ρ hρ r q hr hq
  have hr' : (0:ℝ) < r := by linarith [hS.t₀_ge]
  have hB := hS.pos r hr'
  have hW : 0 < S.W r := pow_pos hB 2
  have hm₀ : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hn₀ : (1:ℝ) ≤ n := by exact_mod_cast hn₁
  have ht : 0 < (m*r:Time) := by
    rw [← NNReal.coe_pos]; push_cast; positivity
  let σ : Fin n → Bool := fun i => decide (i.val < ⌊l*n⌋₊)
  -- the three normalized variables
  have key : ∀ X : Bool → Film → ℝ, (∀ i, AEMeasurable (X i) ρ) →
      (∀ i f, |X i f| ≤ |(d i f:ℝ)|/S.W r+|C i f|/S.B r) → ∀ i, AEMeasurable (X i) ρ ∧
        Integrable (fun f => Real.exp (θ*|X i f|)) ρ ∧ ∫ f, Real.exp (θ*|X i f|) ∂ρ ≤ A := by
    intro X mX hX i
    have hle : ∀ f, Real.exp (θ*|X i f|) ≤
        Real.exp (θ*(|(d i f:ℝ)|/S.W r+|C i f|/S.B r)) := fun f =>
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hX i f) hθ.le)
    have hint : Integrable (fun f => Real.exp (θ*|X i f|)) ρ := (hd i).2.2.1.mono'
      (Real.measurable_exp.comp_aemeasurable ((continuous_abs.measurable.comp_aemeasurable (mX i)).const_mul θ)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun f => by
        rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]; exact hle f)
    exact ⟨mX i,hint,(integral_mono hint (hd i).2.2.1 hle).trans (hd i).2.2.2.1⟩
  have md : ∀ i, Measurable fun f => (d i f:ℝ) := fun i =>
    (measurable_of_countable _).comp (hd i).1
  let X₁ : Bool → Film → ℝ := fun i f => (d i f:ℝ)/S.W r
  let X₂ : Bool → Film → ℝ := fun i f => -((d i f:ℝ)/S.W r)
  let X₃ : Bool → Film → ℝ := fun i f => C i f/S.B r
  have k₁ := key X₁ (fun i => ((md i).div_const _).aemeasurable) fun i f => by
    simp only [X₁]; rw [abs_div,abs_of_pos hW]; exact le_add_of_nonneg_right (by positivity)
  have k₂ := key X₂ (fun i => ((md i).div_const _).neg.aemeasurable) fun i f => by
    simp only [X₂]; rw [abs_neg,abs_div,abs_of_pos hW]
    exact le_add_of_nonneg_right (by positivity)
  have k₃ := key X₃ (fun i => (hd i).2.1.div_const _) fun i f => by
    simp only [X₃]; rw [abs_div,abs_of_pos hB]; exact le_add_of_nonneg_left (by positivity)
  have p₁ := hch ρ X₁ l n hl₀ hl₁ hn k₁
  have p₂ := hch ρ X₂ l n hl₀ hl₁ hn k₂
  have p₃ := hch ρ X₃ l n hl₀ hl₁ hn k₃
  obtain ⟨n',rfl⟩ : ∃ n', n = n'+1 := ⟨n-1,by omega⟩
  obtain ⟨Θ,_,ν,_,R,hR,hs⟩ :=
    stack_law hρ ht (fun i => (hd i).1) (fun i => (hd i).2.2.2.2) n' σ
  set N : ℝ := ((n'+1:ℕ):ℝ) with hNN
  have hN : N ≤ N*m := le_mul_of_one_le_right (by positivity) hm₀
  let μ : Measure (Fin (n'+1) → Film) := Measure.pi fun _ => ρ
  let E : (Bool → Film → ℝ) → Set (Fin (n'+1) → Film) := fun X =>
    {ω | ¬ ∑ i, X (σ i) (ω i) ≤ N*(l*(∫ f, X true f ∂ρ)+(1-l)*(∫ f, X false f ∂ρ))+2*N*(ξ/3)}
  let G : Set Film := {f | ∃ (d : ℤ) (c' : ℝ), |(d:ℝ)-N*(m*r)*q| ≤ ξ*(N*m)*S.W r ∧
    c' ≤ N*(m*r)*U+ξ*(N*m)*S.B r ∧ Stacked (v 0) (m*r) (n'+1) f 0 d c'}
  have hgood : ∀ᵐ ω ∂ρ.prod ν, R ω ∉ E X₁ ∪ E X₂ ∪ E X₃ → ω.1 ∈ G := by
    filter_upwards [hs] with ω hω hn
    simp only [mem_union,not_or] at hn
    obtain ⟨⟨g₁,g₂⟩,g₃⟩ := hn
    have g₁ := not_not.mp g₁
    have g₂ := not_not.mp g₂
    have g₃ := not_not.mp g₃
    simp only [X₁,X₂,X₃,integral_neg,integral_div,Finset.sum_neg_distrib,
      ← Finset.sum_div] at g₁ g₂ g₃
    have hx : (0:ℝ) ≤ N := by positivity
    refine ⟨_,_,?_,?_,hω⟩
    · rw [Int.cast_sum]
      have e₁ : N*(l*((∫ f, (d true f:ℝ) ∂ρ)/S.W r)+(1-l)*((∫ f, (d false f:ℝ) ∂ρ)/S.W r)) =
          N*(m*r)*q/S.W r := by
        rw [mul_assoc N,← h₁]; ring
      have e₂ : N*(l*(-((∫ f, (d true f:ℝ) ∂ρ)/S.W r))+
          (1-l)*(-((∫ f, (d false f:ℝ) ∂ρ)/S.W r))) = -(N*(m*r)*q/S.W r) := by
        rw [← e₁]; ring
      rw [e₁] at g₁
      rw [e₂] at g₂
      have b₁ : |(∑ i, (d (σ i) (R ω i):ℝ)-N*(m*r)*q)/S.W r| ≤ ξ*(N*m) := by
        rw [sub_div]
        refine abs_le.mpr ⟨?_,?_⟩ <;> nlinarith
      rwa [abs_div,abs_of_pos hW,div_le_iff₀ hW] at b₁
    · have e₃ : N*(l*((∫ f, C true f ∂ρ)/S.B r)+(1-l)*((∫ f, C false f ∂ρ)/S.B r)) ≤
          N*(m*r*U+ξ/3*m*S.B r)/S.B r := by
        rw [show N*(l*((∫ f, C true f ∂ρ)/S.B r)+(1-l)*((∫ f, C false f ∂ρ)/S.B r)) =
          N*(l*(∫ f, C true f ∂ρ)+(1-l)*(∫ f, C false f ∂ρ))/S.B r by ring]
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (h₂ U hU) hx) hB.le
      have b₂ := (div_le_iff₀ hB).mp (g₃.trans (add_le_add e₃ le_rfl))
      rw [add_mul,div_mul_cancel₀ _ hB.ne'] at b₂
      have b₃ : 2*N*(ξ/3)*S.B r ≤ 2*(N*m)*(ξ/3)*S.B r := by gcongr
      refine b₂.trans ?_
      nlinarith
  have hprod : (ρ.prod ν).real (Gᶜ ×ˢ univ) = ρ.real Gᶜ := by
    rw [measureReal_prod_prod,probReal_univ,mul_one]
  change ρ.real Gᶜ ≤ _
  calc ρ.real Gᶜ ≤ μ.real (E X₁ ∪ E X₂ ∪ E X₃) := by
        rw [← hprod]
        refine HistoryJoin.pull_bad hR (hgood.mono fun ω hω hb => ?_)
        by_contra hn
        exact hb.1 (hω hn)
    _ ≤ μ.real (E X₁)+μ.real (E X₂)+μ.real (E X₃) :=
        (measureReal_union_le _ _).trans (add_le_add (measureReal_union_le _ _) le_rfl)
    _ ≤ Real.exp (-(c*N))+Real.exp (-(c*N))+Real.exp (-(c*N)) :=
        add_le_add (add_le_add p₁ p₂) p₃
    _ = _ := by ring

end TetrominoDeposition.Shells.Costs
