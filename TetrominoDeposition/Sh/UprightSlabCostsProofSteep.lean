/-
Le Chen. T:sh-order, I10e. P:sh-bar-count III.3. Book, Chapter 20. Test the two
supporting slopes outside the cone. Adapted from Shells.Costs.Steep. For the interval argument
see Chapter 16, P:tt-cost.
-/
module

public import TetrominoDeposition.Sh.UprightSlabCostsProofEither
public import TetrominoDeposition.Sh.UprightSlabCostsProofInputs
public import TetrominoDeposition.Shells.Costs.Steep

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped NNReal

namespace TetrominoDeposition.Sh.Upright.Slab

open Graphical (Counts Time good regular ring Clocks)
open Shells Shells.Variables
open Cell (AxisZ)

open Shells.Costs (before_le le_before layer_mono time_index window_index)

universe u
variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {f : Ω → AxisZ} {S : Scales} {v : ℝ → ℝ}

theorem steep (world : World P f) (paths : UprightPaths.{u}) (h : Dual.Standing S v)
    (hv : 0 ≤ v 0) (hT : Tilt P f S v)
    {D P₀ ξ : ℝ} (hD : 0 < D) (hP : 0 < P₀) (hξ : 0 < ξ) :
    ∃ r₀ : ℝ, S.t₀ ≤ r₀ ∧ ∀ r s : ℝ, r₀ ≤ r → 0 ≤ s → s*S.B r ≤ P₀ →
      ∃ C c M₀ : ℝ, 0 < C ∧ 0 < c ∧ 1 ≤ M₀ ∧
        ∀ K e z : ℝ, M₀ ≤ K →
          P.real {w | ¬ ∀ (a b : Layer) (q : History),
            IsLayer none a → IsLayer none b → e ≤ time a → time b ≤ e+K*r →
            q.Across (f w) none a b →
            (|(q.start:ℝ)-z| ≤ D*K*S.B r^2 ∨ |(q.finish:ℝ)-z| ≤ D*K*S.B r^2) →
              s*|(q.displacement:ℝ)|-(time b-time a)*kappa v s-ξ*K*S.B r ≤ cost (v 0) q} ≤
                C*Real.exp (-(c*K)) := by
  classical
  obtain ⟨C₂,c₂,M₂,r₂,hC₂,hc₂,htilt⟩ := hT 1 P₀ (ξ/12) one_pos hP (by positivity)
  refine ⟨max S.t₀ r₂,le_max_left _ _,fun r s hr hs hsP => ?_⟩
  have hr₁' := (le_max_left _ _).trans hr
  obtain ⟨C₁,hC₁,hfar⟩ := either_layers world paths h hv hD.le (P₀ := P₀+1) (by positivity) hr₁'
  have hr₂' := (le_max_right _ _).trans hr
  have hr₀ : 0 < r := h.t₀_pos.trans_le hr₁'
  have hB := h.B_pos hr₀
  have hW : 0 < S.B r^2 := pow_pos hB 2
  have hκ := h.kappa_nonneg s
  -- the mesh and the largest displacement
  obtain ⟨n₀,hn₀⟩ := exists_nat_ge (6*r*(|v 0|+kappa v s)/(ξ*S.B r))
  let n := n₀+1
  have hn₁ : (1:ℝ) ≤ n := by simp only [n]; push_cast; linarith only [Nat.cast_nonneg (α := ℝ) n₀]
  have hn : (0:ℝ) < n := by linarith only [hn₁]
  have hmesh : 6*r*(|v 0|+kappa v s) ≤ ξ*S.B r*n := by
    have := (div_le_iff₀ (by positivity)).mp hn₀
    simp only [n]; push_cast
    have h₂ : 0 ≤ ξ*S.B r := by positivity
    linarith only [this,h₂]
  let A := 2*C₁+2*|v 0| * r/S.B r
  have hA : 0 ≤ A := by positivity
  let R := (D+A)*n
  have hR : 0 ≤ R := by positivity
  let I := (Finset.range (⌊(n:ℝ)⌋₊+1) ×ˢ Finset.range (⌊(n:ℝ)⌋₊+1)) ×ˢ
    Finset.Icc (-(⌊R⌋+2)) (⌊R⌋+2)
  refine ⟨C₁+I.card*(2*C₂),min 1 (c₂/n),max 1 (n*M₂),by positivity,by positivity,
    le_max_left _ _,?_⟩
  intro K e z hK
  have hK₁ : 1 ≤ K := (le_max_left _ _).trans hK
  have hK₂ : n*M₂ ≤ K := (le_max_right _ _).trans hK
  have hK₀ : 0 < K := by linarith only [hK₁]
  let g := K*r/n
  have hg : 0 < g := by positivity
  have hng : n*g = K*r := by simp only [g]; field_simp
  let κ : (ℕ × ℕ) × ℤ → ℝ := fun i => ((i.1.2:ℝ)+2-i.1.1)*K/n
  let w₀ := K/n*S.B r^2
  have hw₀ : 0 < w₀ := by positivity
  let bad : ℝ → (ℕ × ℕ) × ℤ → Set Ω := fun p i => {w | ¬ ∀ (a b : Layer) (q : History),
    IsLayer none a → IsLayer none b → time a = e+i.1.1*g → time b = e+i.1.1*g+κ i*r →
    q.Across (f w) none a b → |(q.start:ℝ)-(z+i.2*w₀)| ≤ 1*κ i*S.B r^2 →
    p*q.displacement/S.B r-cost (v 0) q ≤ κ i*r*kappa v (p/S.B r)+ξ/12*κ i*S.B r}
  let E : (ℕ × ℕ) × ℤ → Set Ω := fun i =>
    if K/n ≤ κ i then bad (s*S.B r) i ∪ bad (-(s*S.B r)) i else ∅
  let E₀ : Set Ω := {w | ¬ ∀ (a b : Layer) (q : History),
    IsLayer none a → IsLayer none b → e ≤ time a → time b ≤ e+K*r → q.Across (f w) none a b →
    (|(q.start:ℝ)-z| ≤ D*K*S.B r^2 ∨ |(q.finish:ℝ)-z| ≤ D*K*S.B r^2) →
      (P₀+1)*|(q.displacement:ℝ)|/S.B r-C₁*(K+K)*S.B r-2*|v 0| * (K*r) ≤ cost (v 0) q}
  have q₀ : P.real E₀ ≤ C₁*Real.exp (-K) :=
    hfar K e z K hK₁ hK₀.le
  have habs : |s*S.B r| ≤ P₀ := by rwa [abs_of_nonneg (mul_nonneg hs hB.le)]
  have q₁ : ∀ i ∈ I, P.real (E i) ≤ 2*C₂*Real.exp (-(c₂/n*K)) := by
    intro i _
    simp only [E]
    split_ifs with hi
    · have hM : M₂ ≤ κ i := by
        refine le_trans ?_ hi
        rw [le_div_iff₀ hn]; linarith only [hK₂]
      have hx : Real.exp (-(c₂*κ i)) ≤ Real.exp (-(c₂/n*K)) := by
        refine Real.exp_le_exp.mpr (neg_le_neg ?_)
        calc c₂/n*K = c₂*(K/n) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left hi hc₂.le
      have t₁ := htilt (κ i) r (e+i.1.1*g) (z+i.2*w₀) (s*S.B r) hM hr₂' habs
      have t₂ := htilt (κ i) r (e+i.1.1*g) (z+i.2*w₀) (-(s*S.B r)) hM hr₂'
        (by rwa [abs_neg])
      have hx' := mul_le_mul_of_nonneg_left hx hC₂.le
      refine (measureReal_union_le _ _).trans ?_
      linarith only [t₁,t₂,hx']
    · rw [measureReal_empty]; positivity
  have hsub : ∀ᵐ w ∂P, w ∈ {w | ¬ ∀ (a b : Layer) (q : History),
      IsLayer none a → IsLayer none b → e ≤ time a → time b ≤ e+K*r →
      q.Across (f w) none a b →
      (|(q.start:ℝ)-z| ≤ D*K*S.B r^2 ∨ |(q.finish:ℝ)-z| ≤ D*K*S.B r^2) →
        s*|(q.displacement:ℝ)|-(time b-time a)*kappa v s-ξ*K*S.B r ≤ cost (v 0) q} →
      w ∈ E₀ ∪ ⋃ i ∈ I, E i := by
    filter_upwards [world.regular] with w hw hbad
    by_contra hno
    rw [mem_union,not_or] at hno
    obtain ⟨g₀,g₁⟩ := hno
    have g₀ := not_not.mp g₀
    refine hbad fun a b q ha hb hae hbe hq he => ?_
    have hab : time a ≤ time b := by
      have := hq.1.2.2.1
      rw [hq.2.1,hq.2.2] at this
      exact layer_mono this
    have hsd : s*|(q.displacement:ℝ)| ≤ P₀*|(q.displacement:ℝ)|/S.B r := by
      rw [le_div_iff₀ hB]
      have := mul_le_mul_of_nonneg_right hsP (abs_nonneg (q.displacement:ℝ))
      linarith only [this]
    rcases le_or_gt (A*(K*S.B r^2)) |(q.displacement:ℝ)| with hbig | hsmall
    · -- a very long path
      have h₁ := g₀ a b q ha hb hae hbe hq he
      have h₂ : A*(K*S.B r^2)/S.B r ≤ |(q.displacement:ℝ)|/S.B r :=
        div_le_div_of_nonneg_right hbig hB.le
      have h₃ : A*(K*S.B r^2)/S.B r = C₁*(K+K)*S.B r+2*|v 0| * (K*r) := by
        simp only [A]; field_simp; ring
      have h₄ : (P₀+1)*|(q.displacement:ℝ)|/S.B r =
          P₀*|(q.displacement:ℝ)|/S.B r+|(q.displacement:ℝ)|/S.B r := by ring
      have h₅ := mul_nonneg (sub_nonneg.mpr hab) hκ
      have h₆ : 0 ≤ ξ*K*S.B r := by positivity
      linarith only [h₁,h₂,h₃,h₄,h₅,h₆,hsd]
    -- the grid
    obtain ⟨i,hi,hi₁,hi₂⟩ := time_index (R := (n:ℝ)) hg hae
      (by rw [hng]; linarith only [hab,hbe])
    obtain ⟨j,hj,hj₁,hj₂⟩ := time_index (R := (n:ℝ)) hg (hae.trans hab)
      (by rw [hng]; exact hbe)
    have hstart : |(q.start:ℝ)-z| ≤ (R+1)*w₀ := by
      have e₁ : (R+1)*w₀ = (D+A)*(K*S.B r^2)+w₀ := by simp only [R,w₀]; field_simp
      rw [e₁]
      have hA' : 0 ≤ A*(K*S.B r^2) := by positivity
      rcases he with he | he
      · linarith only [he,hA',hw₀]
      · have e₂ : (q.start:ℝ)-z = (q.finish-z)-q.displacement := by
          simp only [History.displacement]; push_cast; ring
        rw [e₂]
        exact (abs_sub _ _).trans (by linarith only [he,hsmall,hw₀])
    obtain ⟨k,hk₁,hk₂⟩ := window_index hw₀ hstart
    let m : (ℕ × ℕ) × ℤ := ((i,j),k)
    have hij : (1:ℝ) ≤ (j:ℝ)+2-i := by
      have h₁ : (i:ℝ)*g ≤ (j+1)*g := by linarith only [hi₁,hj₂,hab]
      have h₂ := le_of_mul_le_mul_right h₁ hg
      linarith only [h₂]
    have hκm : κ m = ((j:ℝ)+2-i)*(K/n) := by simp only [κ,m]; ring
    have hκ₁ : K/n ≤ κ m := by
      rw [hκm]; exact le_mul_of_one_le_left (by positivity) hij
    have hκr : κ m*r = ((j:ℝ)+2-i)*g := by simp only [κ,m,g]; ring
    have hκ₃ : κ m ≤ 3*K := by
      have hj₀ : (j:ℝ) ≤ n := by
        have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        rw [Nat.floor_natCast] at this
        exact_mod_cast this
      have : ((j:ℝ)+2-i) ≤ 3*n := by linarith only [hj₀,hn₁,Nat.cast_nonneg (α := ℝ) i]
      rw [hκm]
      calc _ ≤ 3*n*(K/n) := mul_le_mul_of_nonneg_right this (by positivity)
        _ = 3*K := by field_simp
    have hmI : m ∈ I := Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨hi,hj⟩,hk₁⟩
    have g₂ : w ∉ E m := fun hh => g₁ (mem_biUnion hmI hh)
    simp only [E,ite_eq_left hκ₁,mem_union,not_or] at g₂
    let e₂ := e+i*g+κ m*r
    have he₂ : e₂ = e+j*g+2*g := by simp only [e₂]; rw [hκr]; ring
    obtain ⟨o,ho,ho₁,ho₂,ho₃⟩ := prolong hw ha hb (.inl rfl) (.inl rfl) (before_le hi₁)
      (le_before (t := e₂) (by rw [he₂]; linarith only [hj₂,hg])) hq (v 0)
    have ea : time (before (e+i*g)) = e+i*g := rfl
    have eb : time (before e₂) = e₂ := rfl
    rw [ea,eb] at ho₃
    have hod : o.displacement = q.displacement := by simp only [History.displacement,ho₁,ho₂]
    have hos : |(o.start:ℝ)-(z+k*w₀)| ≤ 1*κ m*S.B r^2 := by
      rw [ho₁,← sub_sub,one_mul]
      exact hk₂.trans (mul_le_mul_of_nonneg_right hκ₁ hW.le)
    have u₁ := not_not.mp g₂.1 _ _ o (.inl rfl) (.inl rfl) rfl rfl ho hos
    have u₂ := not_not.mp g₂.2 _ _ o (.inl rfl) (.inl rfl) rfl rfl ho hos
    rw [hod,mul_div_cancel_right₀ _ hB.ne'] at u₁
    rw [hod,← neg_mul,mul_div_cancel_right₀ _ hB.ne',h.kappa_neg] at u₂
    have d₁ : s*S.B r*q.displacement/S.B r = s*q.displacement := by field_simp
    have d₂ : -s*S.B r*q.displacement/S.B r = -(s*q.displacement) := by field_simp
    rw [d₁] at u₁
    rw [d₂] at u₂
    have u : s*|(q.displacement:ℝ)|-cost (v 0) o ≤ κ m*r*kappa v s+ξ/12*κ m*S.B r := by
      rcases abs_choice (q.displacement:ℝ) with e | e
      · rw [e]; exact u₁
      · rw [e]; linarith only [u₂]
    -- the errors
    have l₁ : κ m*r ≤ (time b-time a)+3*g := by
      rw [hκr]; linarith only [hj₁,hi₂]
    have l₂ := mul_le_mul_of_nonneg_right l₁ hκ
    have l₃ := mul_le_mul_of_nonneg_left
      (show (time a-(e+i*g))+(e₂-time b) ≤ 3*g by rw [he₂]; linarith only [hi₂,hj₁])
      (abs_nonneg (v 0))
    have l₄ : 3*g*(|v 0|+kappa v s) ≤ ξ/2*K*S.B r := by
      have h₁ := mul_le_mul_of_nonneg_left hmesh (by positivity : 0 ≤ K/n/2)
      calc _ = K/n/2*(6*r*(|v 0|+kappa v s)) := by simp only [g]; ring
        _ ≤ K/n/2*(ξ*S.B r*n) := h₁
        _ = _ := by field_simp
    have l₅ : ξ/12*κ m*S.B r ≤ ξ/4*K*S.B r := by
      refine mul_le_mul_of_nonneg_right ?_ hB.le
      have := mul_le_mul_of_nonneg_left hκ₃ (by positivity : 0 ≤ ξ/12)
      linarith only [this]
    have l₆ : 0 ≤ ξ*K*S.B r := by positivity
    linarith only [u,ho₃,l₂,l₃,l₄,l₅,l₆]
  have x₁ : Real.exp (-K) ≤ Real.exp (-(min 1 (c₂/n)*K)) := by
    refine Real.exp_le_exp.mpr (neg_le_neg ?_)
    have := mul_le_mul_of_nonneg_right (min_le_left 1 (c₂/n)) hK₀.le
    linarith only [this]
  have x₂ : Real.exp (-(c₂/n*K)) ≤ Real.exp (-(min 1 (c₂/n)*K)) :=
    Real.exp_le_exp.mpr (neg_le_neg
      (mul_le_mul_of_nonneg_right (min_le_right 1 (c₂/n)) hK₀.le))
  calc _ ≤ P.real (E₀ ∪ ⋃ i ∈ I, E i) :=
        ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hsub)
    _ ≤ P.real E₀+∑ i ∈ I, P.real (E i) :=
        (measureReal_union_le _ _).trans
          (add_le_add le_rfl (measureReal_biUnion_finset_le _ _))
    _ ≤ C₁*Real.exp (-K)+∑ _i ∈ I, 2*C₂*Real.exp (-(c₂/n*K)) :=
        add_le_add q₀ (Finset.sum_le_sum q₁)
    _ = C₁*Real.exp (-K)+I.card*(2*C₂)*Real.exp (-(c₂/n*K)) := by
        rw [Finset.sum_const,nsmul_eq_mul]; ring
    _ ≤ C₁*Real.exp (-(min 1 (c₂/n)*K))+I.card*(2*C₂)*Real.exp (-(min 1 (c₂/n)*K)) := by
        gcongr
    _ = _ := by ring

end TetrominoDeposition.Sh.Upright.Slab
