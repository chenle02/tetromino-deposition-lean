/-
Le Chen. Proof of `UniformReturnSupplyEvery`: the first estimate of
L:mix-n-f08 on the repaired list of lower scores, and both estimates in one statement. The
numbers are those of Mix/ReturnFirst. What concerns the box alone holds in every diagram with
the fraction, since the law of the field is the same; the paths are asked diagram by diagram.
Book, Chapter 19.
-/
module

public import TetrominoDeposition.Mix.ReturnFirst
public import TetrominoDeposition.Mix.ReturnSecond
public import TetrominoDeposition.Mix.LowerScoresEveryTarget

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace TetrominoDeposition.Mix

open Graphical (Counts Time)
open Ages (Diagram)

universe v

section Chain

variable {S : Type v} [MeasurableSpace S] (X : Diagram S)

/-- What holds almost surely for the law of the field holds in every diagram. -/
lemma every_law {P : Counts × Noise → Prop} (h : ∀ᵐ p ∂fieldLaw X, P p) : EveryField X P := by
  intro T _ Y hY
  rw [← law_same hY] at h
  exact ae_of_ae_map (given_field_meas Y).aemeasurable h

/-- An entry of the list: at every start, in every slab of length m and for both signs, a test of
the sites within R that gives a path with the displacement x and a score at least z. -/
def EntryEvery (R : ℝ) (m : Time) (π : ℝ) (z x : ℤ) : Prop :=
  ∀ e : ℤ, e = 1 ∨ e = -1 → ∀ (s : Time) (y : ℤ),
    ∃ F : Set (closeSites y R → Time → ℕ × ℝ), MeasurableSet F ∧
      π ≤ (fieldLaw X).real {p | fieldBox y R s m p ∈ F} ∧
      EveryField X fun p => fieldBox y R s m p ∈ F → ∃ (c : List ℤ) (q : ℝ),
        NoiseRoute X.d p.1 p.2 s true (s + m) y c (y + e * x) q ∧ (z : ℝ) ≤ q

/-- **Out and back.** The first n entries, each followed by its mirror image, give a path that
returns, in a slab of length 2 n m. -/
theorem out_back_every (x₀ : ℤ) {w R : ℝ} (m s : Time) {π : ℕ → ℝ} {z x : ℕ → ℤ} (hπ : ∀ i, 0 ≤ π i)
    (hx : ∀ i, |(x i : ℝ)| + R ≤ w) (n : ℕ) (ent : ∀ i < n, EntryEvery X R m (π i) (z i) (x i)) :
    ∃ F : Set (closeSites x₀ w → Time → ℕ × ℝ), MeasurableSet F ∧
      ∏ i ∈ Finset.range n, π i ^ 2 ≤
        (fieldLaw X).real {p | fieldBox x₀ w s (n * (m + m)) p ∈ F} ∧
      EveryField X fun p => fieldBox x₀ w s (n * (m + m)) p ∈ F → ∃ (c : List ℤ) (q : ℝ),
        NoiseRoute X.d p.1 p.2 s true (s + n * (m + m)) x₀ c x₀ q ∧
          2 * ∑ i ∈ Finset.range n, (z i : ℝ) ≤ q := by
  have := fieldLaw_prob X
  induction n with
  | zero =>
    refine ⟨univ,MeasurableSet.univ,by simp,
      fun T _ Y _ => Filter.Eventually.of_forall fun ω _ => ?_⟩
    have e : s + ((0:ℕ):Time) * (m + m) = s := by simp
    rw [e]
    refine ⟨[],_,NoiseRoute.stop fun v hv => ((window_bounds hv).1.not_ge
      (window_bounds hv).2).elim,?_⟩
    rw [top_closed]
    simp
  | succ n ih =>
    obtain ⟨F,mF,pF,hF⟩ := ih fun i hi => ent i (hi.trans n.lt_succ_self)
    set L : Time := n * (m + m) with hL
    obtain ⟨G₁,m₁,p₁,h₁⟩ := ent n n.lt_succ_self (-1) (Or.inr rfl) (s + L) (x₀ + 1 * x n)
    obtain ⟨G₂,m₂,p₂,h₂⟩ := ent n n.lt_succ_self 1 (Or.inl rfl) (s + (L + m)) x₀
    have i₁ : closeSites (x₀ + 1 * x n) R ⊆ closeSites x₀ w := fun u hu => by
      have hu' : |(u:ℝ) - ((x₀ + 1 * x n : ℤ) : ℝ)| ≤ R := hu
      change |(u:ℝ) - x₀| ≤ w
      have t := abs_add_le ((u:ℝ) - ((x₀ + 1 * x n : ℤ) : ℝ)) (x n)
      have e : (u:ℝ) - ((x₀ + 1 * x n : ℤ) : ℝ) + x n = u - x₀ := by push_cast; ring
      rw [e] at t
      linarith [hx n]
    have i₂ : closeSites x₀ R ⊆ closeSites x₀ w := fun u hu =>
      (show |(u:ℝ) - x₀| ≤ R from hu).trans (by linarith [hx n, abs_nonneg (x n : ℝ)])
    obtain ⟨F₁,mF₁,pF₁,hF₁⟩ := add_slab X i₁ s L m mF m₁
    obtain ⟨F₂,mF₂,pF₂,hF₂⟩ := add_slab X i₂ s (L + m) m mF₁ m₂
    have e : ((n+1 : ℕ) : Time) * (m + m) = L + m + m := by rw [hL]; push_cast; ring
    rw [e]
    refine ⟨F₂,mF₂,?_,?_⟩
    · rw [pF₂,pF₁,Finset.prod_range_succ,mul_assoc,sq]
      exact mul_le_mul pF (mul_le_mul p₁ p₂ (hπ n) measureReal_nonneg)
        (mul_nonneg (hπ n) (hπ n)) measureReal_nonneg
    · intro T _ Y hY
      filter_upwards [hF T Y hY,h₁ T Y hY,h₂ T Y hY,every_law X hF₁ T Y hY,
        every_law X hF₂ T Y hY] with p k k₁ k₂ j₁ j₂ hp
      obtain ⟨hp₁,g₂⟩ := j₂.mp hp
      obtain ⟨g,g₁⟩ := j₁.mp hp₁
      obtain ⟨c,q,r,hq⟩ := k g
      obtain ⟨c₁,q₁,r₁,hq₁⟩ := k₁ g₁
      obtain ⟨c₂,q₂,r₂,hq₂⟩ := k₂ g₂
      have back : x₀ + 1 * x n + -1 * x n = x₀ := by ring
      rw [back, add_assoc] at r₁
      rw [add_assoc] at r₂
      have t₁ : s + L ≤ s + (L + m) := add_le_add le_rfl le_self_add
      have t₂ : s + (L + m) ≤ s + (L + m + m) := add_le_add le_rfl le_self_add
      have a := r₂.append (show before true (s + (L+m)) (s + (L+m+m)) from t₂) t₁ r₁
      have b := a.append (show before true (s + L) (s + (L+m+m)) from t₁.trans t₂)
        (le_self_add : s ≤ s + L) r
      refine ⟨_,_,b,?_⟩
      rw [Finset.sum_range_succ]
      linarith

end Chain

/-- **The first estimate.** The width and the unit of length depend on b alone. The constant C₀ may
be increased: the bounds on w and l₀ become weaker, and fewer lengths are asked for. -/
theorem return_first_every (hr : UniformStickyRate.{v}) (hs : UniformLowerScoresEvery.{v}) :
    ∃ C₀ : ℝ, 1 ≤ C₀ ∧ ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S) (b : ℝ),
      0 < b → b ≤ 1/2 → stickyRate X (2*b) ≤ 8 * stickyRate X b →
        ∃ w l₀ : ℕ, 1 ≤ w ∧ 1 ≤ l₀ ∧ (w:ℝ) ≤ C₀ * b^(-6:ℝ) ∧ (l₀:ℝ) ≤ C₀ * b^(-6:ℝ) ∧
          ∀ m : ℕ, C₀ * b^(-6:ℝ) ≤ ((m * l₀ : ℕ) : ℝ) → ∀ (s : Time) (x₀ : ℤ),
            let l : Time := ((m * l₀ : ℕ) : Time)
            let g : ℝ := X.speed 0
            ∃ F : Set (closeSites x₀ w → Time → ℕ × ℝ), MeasurableSet F ∧
              Real.exp (-(1.1 * l * stickyRate X b)) ≤
                (fieldLaw X).real {p | fieldBox x₀ w s l p ∈ F} ∧
              EveryField X fun p => fieldBox x₀ w s l p ∈ F → ∃ (c : List ℤ) (q : ℝ),
                NoiseRoute X.d p.1 p.2 s true (s + l) x₀ c x₀ q ∧ g * l + b * l ≤ q := by
  obtain ⟨σ,a,C',y₀,-,-,ha,-,-,-,rate⟩ := hr
  obtain ⟨Θ,C,c,H,C₁,C₂,hΘ,hC,hc,hH,hC₁,hC₂,scores⟩ := hs
  let K : ℝ := max C₂ (((|Real.log (C/c)| + 12) / (0.08 * a))^2)
  have K2 : C₂ ≤ K := le_max_left _ _
  have K1 : 1 ≤ K := hC₂.trans K2
  refine ⟨(K+1) * (3*H + 2*C₁),by nlinarith,fun S _ X b hb hb2 hd => ?_⟩
  have hb1 : b ≤ 1 := by linarith
  obtain ⟨-,-,-,conv,bounds,-⟩ := rate S X
  obtain ⟨one,list⟩ := scores S X
  obtain ⟨low,-⟩ := bounds b hb hb1
  obtain ⟨θ,hθ,hθ',list⟩ := list b K hb hb2 K2
  set m : ℕ := ⌈K * b^(-4:ℝ)⌉₊ with hm
  -- the powers of b
  have b2 : 0 < b^(-2:ℝ) := Real.rpow_pos_of_pos hb _
  have b4 : 1 ≤ b^(-4:ℝ) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hb hb1 (by norm_num)
  have b46 : b^(-4:ℝ) ≤ b^(-6:ℝ) := Real.rpow_le_rpow_of_exponent_ge hb hb1 (by norm_num)
  have b6 : b^(-6:ℝ) = b^(-2:ℝ) * b^(-4:ℝ) := by rw [← Real.rpow_add hb]; norm_num
  have mlow : K * b^(-4:ℝ) ≤ m := Nat.le_ceil _
  have m1 : (1:ℝ) ≤ m := le_trans (by nlinarith) mlow
  have m0 : (0:ℝ) < m := by linarith
  have mup : (m:ℝ) ≤ (K+1) * b^(-4:ℝ) := by
    have := (Nat.ceil_lt_add_one (by positivity : 0 ≤ K * b^(-4:ℝ))).le
    rw [← hm] at this
    linarith
  have mnat : 1 ≤ m := by exact_mod_cast m1
  have mup6 : (m:ℝ) ≤ (K+1) * b^(-6:ℝ) :=
    mup.trans (mul_le_mul_of_nonneg_left b46 (by linarith))
  have wlow : 2 * (H * m) ≤ (⌈2 * (H * m)⌉₊ : ℝ) := Nat.le_ceil _
  have wup : (⌈2 * (H * m)⌉₊ : ℝ) ≤ 3 * H * m := by
    have := (Nat.ceil_lt_add_one (by positivity : 0 ≤ 2 * (H * (m:ℝ)))).le
    nlinarith
  have p6 : 0 < (K+1) * b^(-6:ℝ) := by positivity
  refine ⟨⌈2 * (H * m)⌉₊,2*m,Nat.ceil_pos.mpr (by positivity),by omega,?_,?_,
    fun N hN s x₀ => ?_⟩
  · have := mul_le_mul_of_nonneg_left mup6 (by positivity : 0 ≤ 3 * H)
    nlinarith
  · push_cast
    nlinarith
  -- the number of entries
  have hN' : C₁ * b^(-2:ℝ) ≤ N := by
    have h1 : (K+1) * (2*C₁) * b^(-6:ℝ) ≤ N * (2*m) := by
      push_cast at hN
      refine le_trans ?_ hN
      nlinarith
    have h2 : (N:ℝ) * (2*m) ≤ N * (2 * ((K+1) * b^(-4:ℝ))) :=
      mul_le_mul_of_nonneg_left (by linarith) N.cast_nonneg
    rw [b6] at h1
    refine le_of_mul_le_mul_right (a := 2 * ((K+1) * b^(-4:ℝ))) ?_ (by positivity)
    calc _ = (K+1) * (2*C₁) * (b^(-2:ℝ) * b^(-4:ℝ)) := by ring
      _ ≤ _ := h1.trans h2
  obtain ⟨z,x,zlow,zup,xle,tests⟩ := list N hN'
  obtain ⟨-,one⟩ := one m θ mnat hθ.le hθ'.le
  have one := one (1.002 * b) (by positivity)
  let z' : ℕ → ℤ := fun i => if h : i < N then z ⟨i,h⟩ else 0
  let x' : ℕ → ℤ := fun i => if h : i < N then x ⟨i,h⟩ else 0
  let π : ℕ → ℝ := fun i => c * (m:ℝ)^(-5:ℝ) * tiltMean X θ m * Real.exp (-(θ * z' i))
  have sumz : ∑ i ∈ Finset.range N, (z' i : ℝ) = ∑ i, (z i : ℝ) := by
    rw [Finset.sum_range]
    exact Finset.sum_congr rfl fun i _ => by simp [z']
  have Z0 : 0 ≤ tiltMean X θ m := integral_nonneg fun _ => (Real.exp_pos _).le
  have hx : ∀ i, |(x' i : ℝ)| + H * m ≤ (⌈2 * (H * m)⌉₊ : ℝ) := fun i => by
    have : |(x' i : ℝ)| ≤ H * m := by
      by_cases h : i < N
      · simp only [x', h, dite_true]; exact xle _
      · simp only [x', h, dite_false, Int.cast_zero, abs_zero]; positivity
    linarith
  have ent : ∀ i < N, EntryEvery X (H * m) (m : Time) (π i) (z' i) (x' i) := fun i h e he s y => by
    obtain ⟨F,mF,pF,hF⟩ := tests ⟨i,h⟩ e he s y
    refine ⟨F,mF,?_,?_⟩
    · simp only [π, z', h, dite_true]; exact pF
    · intro T _ Y hY
      filter_upwards [hF T Y hY] with p k hp
      obtain ⟨l,q,r,h₁,-⟩ := k hp
      simp only [z', x', h, dite_true]
      exact ⟨l,q,r,h₁⟩
  obtain ⟨F,mF,pF,hF⟩ := out_back_every X x₀ (m : Time) s (fun i => by positivity) hx N ent
  have el : ((N * (2*m) : ℕ) : Time) = N * ((m:Time) + m) := by push_cast; ring
  have elr : (((N * (2*m) : ℕ) : Time) : ℝ) = 2 * (m * N) := by push_cast; ring
  rw [← el] at pF hF
  refine ⟨F,mF,le_trans ?_ pF,?_⟩
  · have hKm : K ≤ b^4 * m := by
      have h := mul_le_mul_of_nonneg_left mlow (by positivity : 0 ≤ b^4)
      have e : b^4 * b^(-4:ℝ) = 1 := by
        rw [← Real.rpow_natCast, ← Real.rpow_add hb]; norm_num
      calc K = b^4 * (K * b^(-4:ℝ)) := by rw [mul_left_comm, e, mul_one]
        _ ≤ _ := h
    have f := factor_cost (C := C) ha hc (by linarith) hb m1 (le_max_right _ _) hKm
    have near := rate_near conv hb hd
    have cost : Real.exp (-(m * (1.1 * stickyRate X b))) ≤ c * (m:ℝ)^(-5:ℝ) / (C * m) *
        Real.exp (-(m * stickyRate X (1.002 * b))) := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_right f (Real.exp_pos _).le)
      rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have pos : 0 ≤ stickyRate X b := le_trans (by positivity) low
      have t : m * (0.08 * (a * b^2) + stickyRate X (1.002 * b)) ≤
          m * (1.1 * stickyRate X b) := mul_le_mul_of_nonneg_left (by linarith) m0.le
      linarith
    have all := entries_cost (N := N) m0 hθ.le (by positivity) (by linarith : 0 < C)
      (fun i => (z' i : ℝ)) (by rw [sumz]; exact zup) one cost
    rw [Finset.prod_pow]
    refine le_trans (le_of_eq ?_) (pow_le_pow_left₀ (by positivity) all 2)
    rw [elr, ← Real.exp_natCast_mul, ← Real.exp_natCast_mul]
    congr 1; push_cast; ring
  · intro T _ Y hY
    filter_upwards [hF T Y hY] with p k hp
    obtain ⟨l,q,r,hq⟩ := k hp
    refine ⟨l,q,r,le_trans ?_ hq⟩
    rw [sumz, elr]
    linarith

/-- **The estimates for one field from the rate and the list, repaired.** -/
theorem uniformReturnSupplyEvery : UniformReturnSupplyEvery.{v} := by
  intro hr hs
  obtain ⟨C₁,h₁,first⟩ := return_first_every hr hs
  obtain ⟨C₂,B,h₂,hB,second⟩ := return_second hr
  refine ⟨max C₁ C₂,B,h₁.trans (le_max_left _ _),hB,fun S _ X b hb hb2 hd => ?_⟩
  obtain ⟨w,l₀,hw,hl,wC,lC,first⟩ := first S X b hb hb2 hd
  have p6 : 0 ≤ b^(-6:ℝ) := Real.rpow_nonneg hb.le _
  have k₁ : C₁ * b^(-6:ℝ) ≤ max C₁ C₂ * b^(-6:ℝ) :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) p6
  have k₂ : C₂ * b^(-6:ℝ) ≤ max C₁ C₂ * b^(-6:ℝ) :=
    mul_le_mul_of_nonneg_right (le_max_right _ _) p6
  refine ⟨w,l₀,hw,hl,wC.trans k₁,lC.trans k₁,fun m hm s x₀ => ?_⟩
  obtain ⟨F₁,m₁,p₁,good₁⟩ := first m (k₁.trans hm) s x₀
  have wl : w ≤ m * l₀ := by exact_mod_cast (wC.trans k₁).trans hm
  have el : (((m * l₀ : ℕ) : Time) : ℝ) = ((m * l₀ : ℕ) : ℝ) := NNReal.coe_natCast _
  obtain ⟨F₂,m₂,p₂,good₂⟩ := second S X b hb hb2 hd (m * l₀) w (k₂.trans hm) wl
    (B * ((m * l₀ : ℕ) : Time)) (by rw [el]) s x₀
  refine ⟨F₁,F₂,m₁,m₂,p₁,p₂.trans_eq (by rw [el]),fun T _ Y hY => ?_⟩
  filter_upwards [good₁ T Y hY,good₂ T Y hY] with ω g₁ g₂
  refine ⟨g₁,fun hF => ?_⟩
  obtain ⟨n₁,n₂⟩ := g₂ hF
  refine ⟨fun s' e t x c y q p => n₁ ⟨s',e,t,x,c,y,q,by rw [← el]; exact p⟩,?_⟩
  intro s₁ e₁ t₁ x₁ c₁ y₁ q₁ s₂ e₂ t₂ x₂ c₂ y₂ q₂ a₁ a₂
  by_contra no
  exact n₂ ⟨s₁,e₁,t₁,x₁,c₁,y₁,q₁,s₂,e₂,t₂,x₂,c₂,y₂,q₂,by rw [← el]; exact a₁,
    by rw [← el]; exact a₂,no⟩

end TetrominoDeposition.Mix
