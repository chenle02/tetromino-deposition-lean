/-
Le Chen. Proof of `UniformReturnSupply`, sixth part: the chance that some
window test of `wins` is passed. Book, Chapter 19, L:mix-n-f08, "One marginal". Three errors:
a path that leaves the region, a site whose S noise is low, and an integer window with a high
score.
-/
module

public import TetrominoDeposition.Mix.ReturnWindow
public import TetrominoDeposition.Mix.ScoreBias

@[expose] public section
noncomputable section

open Function MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace TetrominoDeposition.Mix

open Graphical Cell Cell.DisjCert Bridge
open Ages (Diagram)

universe v

section Union

variable {S : Type v} [MeasurableSpace S] (X : Diagram S)

/-- The sites within m of x₀. -/
def rowSites (x₀ : ℤ) (m : ℕ) : Finset ℤ := Finset.Icc (x₀ - m) (x₀ + m)

lemma mem_row {x₀ x : ℤ} {m : ℕ} : x ∈ rowSites x₀ m ↔ |(x:ℝ) - x₀| ≤ m := by
  rw [rowSites, Finset.mem_Icc, abs_le]
  constructor
  · rintro ⟨h,k⟩
    have h' : ((x₀ - m : ℤ):ℝ) ≤ x := Int.cast_le.mpr h
    have k' : (x:ℝ) ≤ ((x₀ + m : ℤ):ℝ) := Int.cast_le.mpr k
    push_cast at h' k'
    constructor <;> linarith
  · rintro ⟨h,k⟩
    constructor
    · refine Int.cast_le (R := ℝ).mp ?_
      push_cast
      linarith
    · refine Int.cast_le (R := ℝ).mp ?_
      push_cast
      linarith

lemma row_card (x₀ : ℤ) (m : ℕ) : (rowSites x₀ m).card = 2*m+1 := by
  rw [rowSites, Int.card_Icc]
  omega

/-- A union over a finite set with one bound for all members. -/
lemma union_le {ι Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (s : Finset ι) (E : ι → Set Ω)
    {p : ℝ} (h : ∀ i ∈ s, P (E i) ≤ ENNReal.ofReal p) :
    P {ω | ∃ i ∈ s, ω ∈ E i} ≤ ENNReal.ofReal (s.card * p) := by
  have e : {ω | ∃ i ∈ s, ω ∈ E i} = ⋃ i ∈ s, E i := by ext; simp
  rw [e]
  refine (measure_biUnion_finset_le s E).trans ((Finset.sum_le_card_nsmul s _ _ h).trans_eq ?_)
  rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, nsmul_eq_mul]

/-- **The three errors.** A path that takes more than J steps, a site that is not steady, or an
integer window whose score is high. -/
theorem wins_union (hp : ∀ b : ℝ, 0 < b → ∀ m : ℕ, 1 ≤ m → 0 < gainChance X b m)
    (h0 : stickyRate X 0 = 0) (hc : ConvexOn ℝ (Ici 0) (stickyRate X)) (hg : 0 ≤ X.speed 0)
    (Q : Set Time) (s : Time) (x₀ : ℤ) {l : ℕ} (hl : 1 ≤ l) {W : ℝ} (hW : W ≤ l) (J : ℕ)
    {δ η G : ℝ} (hδ : 0 ≤ δ) (hη : 0 < η) (hG : η * l + 2 * X.speed 0 + 2 * δ ≤ G) :
    X.law {ω | ∃ w ∈ wins X Q s (s + (l:Time)) x₀ W (X.speed 0) G,
        w.z ≤ WinScore (X.N ω) (X.B ω) w} ≤
      ENNReal.ofReal ((2*l+1) * ((3*l)^(J+1) / (J+1).factorial) +
        (2*(l+J)+1) * (l * (2 * Real.exp (-(δ^2/2)))) +
        (2*l+1) * ((l+1) * ((l+1) * Real.exp (-(l * stickyRate X η))))) := by
  let Z := rowSites x₀ l
  let Z' := rowSites x₀ (l+J)
  let L : ℤ → Set S := fun y => {ω | ∃ v ∈ Icc s (s + (l:Time)), ∃ d x q,
    NoiseRoute 0 (eClocks X ω) (sNoise X ω) v true (s + (l:Time)) y d x q ∧ J < d.length}
  let V : ℤ → ℕ → Set S := fun x i => {ω | ∃ v ∈ Icc (s + (i:Time)) (s + ((i+1:ℕ):Time)),
    sNoise X ω x (s + ((i+1:ℕ):Time)) - sNoise X ω x v < -δ ∨
      sNoise X ω x v - sNoise X ω x (s + (i:Time)) < -δ}
  let H : ℤ → ℕ → ℕ → Set S := fun y i k => {ω | k ≤ l ∧
    X.speed 0 * (k:ℝ) + η * l ≤ X.score (s + (i:Time) : Time) (k:Time) 0 y ω}
  have hN := (stickyBridge S X).1
  have b₁ : X.law {ω | ∃ y ∈ Z, ω ∈ L y} ≤
      ENNReal.ofReal ((2*l+1) * ((3*l)^(J+1) / (J+1).factorial)) := by
    refine (union_le Z L (p := (3*l)^(J+1) / (J+1).factorial) fun y _ => ?_).trans_eq
      (by rw [row_card]; push_cast; rfl)
    have k := long_prob hN.toStickyNoise (show s ≤ s + (l:Time) from le_self_add) y J
    refine k.trans_eq ?_
    congr 4
    push_cast
    ring
  have b₂ : X.law {ω | ∃ x ∈ Z', ω ∈ {ω | ∃ i ∈ Finset.range l, ω ∈ V x i}} ≤
      ENNReal.ofReal ((2*(l+J)+1) * (l * (2 * Real.exp (-(δ^2/2))))) := by
    refine (union_le Z' _ fun x _ => (union_le (Finset.range l) (V x)
      (p := 2 * Real.exp (-(δ^2/2))) fun i _ => ?_)).trans_eq
      (by rw [row_card, Finset.card_range]; push_cast; rfl)
    refine unit_deficit X x (by gcongr; omega) ?_ hδ
    push_cast
    linarith
  have b₃ : X.law {ω | ∃ y ∈ Z, ω ∈ {ω | ∃ i ∈ Finset.range (l+1),
        ω ∈ {ω | ∃ k ∈ Finset.range (l+1), ω ∈ H y i k}}} ≤
      ENNReal.ofReal ((2*l+1) * ((l+1) * ((l+1) * Real.exp (-(l * stickyRate X η))))) := by
    refine (union_le Z _ fun y _ => (union_le (Finset.range (l+1)) _
      fun i _ => (union_le (Finset.range (l+1)) (H y i)
        (p := Real.exp (-(l * stickyRate X η))) fun k hk => ?_))).trans_eq
      (by rw [row_card, Finset.card_range]; push_cast; rfl)
    have hsub : H y i k ⊆ {ω | X.speed 0 * (k:ℝ) + η * l ≤
        X.score (s + (i:Time) : Time) (k:Time) 0 y ω} := fun _ h => h.2
    exact (measure_mono hsub).trans
      (window_chance X hp h0 hc (by have := Finset.mem_range.mp hk; omega) hη hl _ y)
  rw [ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_add (by positivity) (by positivity)]
  refine le_trans (measure_mono_ae ?_) ((measure_union_le ({ω | ∃ y ∈ Z, ω ∈ L y} ∪
    {ω | ∃ x ∈ Z', ω ∈ {ω | ∃ i ∈ Finset.range l, ω ∈ V x i}}) _).trans
      (add_le_add ((measure_union_le _ _).trans (add_le_add b₁ b₂)) b₃))
  filter_upwards [search_event X.clocks.1, regular_ae hN.clocks] with ω hω hE
  rintro ⟨_,⟨u,v,huv,y,z,-,-,hsu,hv,hy,he,rfl⟩,hz⟩
  by_cases k₁ : ∃ y ∈ Z, ω ∈ L y
  · exact Or.inl (Or.inl k₁)
  by_cases k₂ : ∃ x ∈ Z', ω ∈ {ω | ∃ i ∈ Finset.range l, ω ∈ V x i}
  · exact Or.inl (Or.inr k₂)
  refine Or.inr ?_
  have hyZ : y ∈ Z := mem_row.mpr (hy.trans hW)
  obtain ⟨c,x,q,hr,hq⟩ := test_path X hω.1 hω.2 huv y hz
  -- the path has at most J steps
  have hJ : c.length ≤ J := by
    obtain ⟨m,q₀,top⟩ := stay_path hE (sNoise X ω) v y true (s + (l:Time))
    obtain ⟨q',hr'⟩ := hr.unpaid
    by_contra hJ
    refine k₁ ⟨y,hyZ,u,⟨hsu,huv.trans hv⟩,_,_,_,top.join (show v ≤ _ from hv) huv hr',?_⟩
    rw [List.length_append]
    omega
  have hxZ : x ∈ Z' := by
    refine mem_row.mpr ?_
    have r := hr.reach
    have hJ' : (c.length:ℝ) ≤ J := by exact_mod_cast hJ
    have := abs_sub_le (x:ℝ) y x₀
    push_cast
    linarith
  have hyZ' : y ∈ Z' := by
    refine mem_row.mpr ((hy.trans hW).trans ?_)
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) J]
  have steady {z : ℤ} (hz : z ∈ Z') : SteadyEnds X ω s l δ z := by
    intro i hi v hv
    by_contra k
    rw [not_and_or, not_le, not_le] at k
    exact k₂ ⟨z,hz,i,Finset.mem_range.mpr hi,v,hv,k⟩
  obtain ⟨i,j,hij,hjl,k⟩ := round_out X hω.1 hω.2 hsu huv hv hg hδ hr (he.trans hq)
    (steady hxZ) (steady hyZ')
  exact ⟨y,hyZ,i,Finset.mem_range.mpr (by omega),j-i,Finset.mem_range.mpr (by omega),by omega,
    le_trans (by linarith) k⟩

end Union

/-! ### The numbers -/

/-- A long path costs C l. -/
lemma long_number {C : ℝ} {D l : ℕ} (hD : C + 9 ≤ D) :
    (3*(l:ℝ))^(D*l+1) / (D*l+1).factorial ≤ Real.exp (-(l*C)) := by
  have he : Real.exp 1 < 2.72 := Real.exp_one_lt_d9.trans (by norm_num)
  have hl : (0:ℝ) ≤ l := Nat.cast_nonneg _
  have h := Real.pow_div_factorial_le_exp (Real.exp 1 * (3*l)) (by positivity) (D*l+1)
  have e : (3*(l:ℝ))^(D*l+1) / (D*l+1).factorial =
      Real.exp (-((D*l+1:ℕ):ℝ)) * ((Real.exp 1 * (3*l))^(D*l+1) / (D*l+1).factorial) := by
    rw [mul_pow (Real.exp 1), ← Real.exp_natCast_mul, mul_one, mul_div_assoc, ← mul_assoc,
      ← Real.exp_add,
      neg_add_cancel, Real.exp_zero, one_mul]
  rw [e]
  refine (mul_le_mul_of_nonneg_left h (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  push_cast
  nlinarith [mul_le_mul_of_nonneg_right hD hl, mul_le_mul_of_nonneg_right he.le hl]

/-- The number of cases is paid by a part of the rate. -/
lemma cases_number {a b K C₀ l : ℝ} (ha : 0 < a) (h1 : 1 ≤ C₀) (hl : 1 ≤ l)
    (hC : 720 * K / (0.05*a)^6 ≤ C₀) (hb : C₀ ≤ l * b^6) :
    K * l^3 ≤ Real.exp (0.05 * (l * (a * b^2))) := by
  have hx : 0 ≤ 0.05 * (l * (a * b^2)) := by positivity
  have h := Real.pow_div_factorial_le_exp _ hx 6
  refine le_trans ?_ h
  have e : (0.05 * (l * (a * b^2)))^6 = (0.05*a)^6 * (l * b^6)^2 * l^4 := by ring
  rw [e, show (Nat.factorial 6 : ℝ) = 720 by norm_num [Nat.factorial], le_div_iff₀ (by norm_num)]
  rw [div_le_iff₀ (by positivity)] at hC
  have h2 : C₀ ≤ (l * b^6)^2 := by nlinarith
  have h3 : l^3 ≤ l^4 := pow_le_pow_right₀ hl (by norm_num)
  calc K * l^3 * 720 = (720 * K) * l^3 := by ring
    _ ≤ (C₀ * (0.05*a)^6) * l^4 := by gcongr
    _ ≤ ((l * b^6)^2 * (0.05*a)^6) * l^4 := by gcongr
    _ = _ := by ring

/-- (E:mix-n-f08-1), **one marginal.** The constant comes before the fraction. In a slab of l ≥ C₀
b^(-6) units some window test at the gain 0.994 b l is passed with chance at most exp(-0.88 l I(b)),
and some test at the gain 2.99 b l with chance at most exp(-1.95 l I(b)). -/
theorem one_marginal (hr : UniformStickyRate.{v}) :
    ∃ C₀ : ℝ, 1 ≤ C₀ ∧ ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S) (b : ℝ),
      0 < b → b ≤ 1/2 → stickyRate X (2*b) ≤ 8 * stickyRate X b →
        ∀ l : ℕ, C₀ * b^(-6:ℝ) ≤ l → ∀ (Q : Set Time) (s : Time) (x₀ : ℤ) (W : ℝ), W ≤ l →
          X.law {ω | ∃ w ∈ wins X Q s (s + (l:Time)) x₀ W (X.speed 0) (0.994 * (b * l)),
              w.z ≤ WinScore (X.N ω) (X.B ω) w} ≤
            ENNReal.ofReal (Real.exp (-(0.88 * l * stickyRate X b))) ∧
          X.law {ω | ∃ w ∈ wins X Q s (s + (l:Time)) x₀ W (X.speed 0) (2.99 * (b * l)),
              w.z ≤ WinScore (X.N ω) (X.B ω) w} ≤
            ENNReal.ofReal (Real.exp (-(1.95 * l * stickyRate X b))) := by
  obtain ⟨σ,a,C,y₀,hσ,-,ha,hC,-,-,rate⟩ := hr
  obtain ⟨C',-,score⟩ := uniformScore.{v} 0 le_rfl
  let D : ℕ := ⌈C + 9⌉₊
  let K : ℝ := 4*D + 21
  have hK : 0 ≤ K := by positivity
  refine ⟨31000 + 2000000*C + 720 * K / (0.05*a)^6,?_,fun S _ X b hb hb2 hd l hl Q s x₀ W hW => ?_⟩
  · have : 0 ≤ 720 * K / (0.05*a)^6 := by positivity
    linarith
  set C₀ : ℝ := 31000 + 2000000*C + 720 * K / (0.05*a)^6 with hC₀
  have p0 : 0 ≤ 720 * K / (0.05*a)^6 := by positivity
  have hb1 : b ≤ 1 := by linarith
  obtain ⟨pos,zero,-,conv,bounds,-⟩ := rate S X
  have hg : 0 ≤ X.speed 0 := (abs_nonneg _).trans ((score S X).2.2.2.2.1 0).2
  have hg' : X.speed 0 ≤ 31 := by
    have h1 : X.speed 0 ≤ 1 + 8 * (Real.exp 1 + 1) := (score S X).2.2.2.2.2
    have : Real.exp 1 < 2.72 := Real.exp_one_lt_d9.trans (by norm_num)
    linarith
  -- the length of the slab
  have hl6 : C₀ ≤ l * b^6 := by
    have e : b^(-6:ℝ) * b^6 = 1 := by
      rw [Real.rpow_neg hb.le, show (6:ℝ) = ((6:ℕ):ℝ) by norm_num, Real.rpow_natCast,
        inv_mul_cancel₀ (by positivity)]
    calc C₀ = C₀ * b^(-6:ℝ) * b^6 := by rw [mul_assoc, e, mul_one]
      _ ≤ _ := mul_le_mul_of_nonneg_right hl (by positivity)
  have l0 : (0:ℝ) ≤ l := Nat.cast_nonneg _
  have hl2 : C₀ ≤ l * b^2 :=
    hl6.trans (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hb.le hb1 (by norm_num)) l0)
  have hl1 : C₀ ≤ l * b := by
    refine hl2.trans (mul_le_mul_of_nonneg_left ?_ l0)
    nlinarith
  have hl' : (1:ℝ) ≤ l := by nlinarith
  have hl'' : 1 ≤ l := by exact_mod_cast hl'
  have hD : C + 9 ≤ D := Nat.le_ceil _
  -- one gain
  have main (η G : ℝ) (hη : 0 < η) (hη1 : η ≤ 1) (hG : η * l + 0.004 * (b * l) ≤ G) :
      X.law {ω | ∃ w ∈ wins X Q s (s + (l:Time)) x₀ W (X.speed 0) G,
          w.z ≤ WinScore (X.N ω) (X.B ω) w} ≤
        ENNReal.ofReal (K * l^3 * Real.exp (-(l * stickyRate X η))) := by
    have hI : stickyRate X η ≤ C := by
      refine (bounds η hη hη1).2.trans ?_
      have := Real.rpow_le_one hη.le hη1 (show 0 ≤ 1+σ by linarith)
      nlinarith
    refine (wins_union X (fun b hb => (pos b hb).1) zero conv hg Q s x₀ hl'' hW (D*l)
      (δ := 0.001 * (b * l)) (by positivity) hη (by nlinarith)).trans
        (ENNReal.ofReal_le_ofReal ?_)
    set E := Real.exp (-(l * stickyRate X η)) with hE
    have E0 : 0 < E := Real.exp_pos _
    have e1 : (3*(l:ℝ))^(D*l+1) / (D*l+1).factorial ≤ E :=
      (long_number hD).trans (Real.exp_le_exp.mpr (by nlinarith))
    have e2 : Real.exp (-((0.001 * (b * l))^2/2)) ≤ E := by
      refine Real.exp_le_exp.mpr ?_
      have h1 : 2000000 * C ≤ l * b^2 := by linarith
      have h2 := mul_le_mul_of_nonneg_left h1 l0
      have h3 := mul_le_mul_of_nonneg_left hI l0
      nlinarith
    have hD0 : (0:ℝ) ≤ D := Nat.cast_nonneg _
    have q1 : (l:ℝ) ≤ l^3 := le_self_pow₀ hl' (by norm_num)
    have q2 : (l:ℝ)^2 ≤ l^3 := pow_le_pow_right₀ hl' (by norm_num)
    have k1 : (2*(l:ℝ)+1) * ((3*l)^(D*l+1) / (D*l+1).factorial) ≤ 3 * l^3 * E := by
      gcongr
      linarith
    have k2 : (2*((l:ℝ)+(D*l:ℕ))+1) * (l * (2 * Real.exp (-((0.001 * (b * l))^2/2)))) ≤
        (4*D+6) * l^3 * E := by
      calc _ ≤ ((2*D+3) * l) * (l * (2 * E)) := by
            gcongr
            push_cast
            nlinarith
        _ = (4*D+6) * l^2 * E := by ring
        _ ≤ _ := by gcongr
    have k3 : (2*(l:ℝ)+1) * ((l+1) * ((l+1) * E)) ≤ 12 * l^3 * E := by
      calc _ ≤ (3*l) * ((2*l) * ((2*l) * E)) := by gcongr <;> linarith
        _ = _ := by ring
    calc _ ≤ 3 * l^3 * E + (4*D+6) * l^3 * E + 12 * l^3 * E := add_le_add (add_le_add k1 k2) k3
      _ = _ := by simp only [K]; ring
  have low := (bounds b hb hb1).1
  have many : K * (l:ℝ)^3 ≤ Real.exp (0.05 * (l * stickyRate X b)) := by
    refine (cases_number ha (by linarith) hl' (by linarith) hl6).trans ?_
    gcongr
  have finish (η ν : ℝ) (h : (ν + 0.05) * stickyRate X b ≤ stickyRate X η) :
      K * l^3 * Real.exp (-(l * stickyRate X η)) ≤ Real.exp (-(ν * l * stickyRate X b)) := by
    refine (mul_le_mul_of_nonneg_right many (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    nlinarith [mul_le_mul_of_nonneg_left h l0]
  constructor
  · refine (main (0.99*b) _ (by positivity) (by linarith) (by linarith)).trans
      (ENNReal.ofReal_le_ofReal (finish _ _ ?_))
    have := Cell.Return.rate_below conv hb hd
    linarith
  · refine (main (2*b) _ (by positivity) (by linarith) (by nlinarith)).trans
      (ENNReal.ofReal_le_ofReal (finish _ _ ?_))
    have := Cell.Return.rate_double conv zero hb
    linarith

/-- **The two exclusions of `UniformReturn`**, with the constant before the fraction: a piece at
3 b l has chance at most exp(-1.95 l I(b)), and two pieces at 0.995 b l without a common point have
chance at most exp(-1.76 l I(b)). -/
theorem two_exclusions (hr : UniformStickyRate.{v}) :
    ∃ C₀ : ℝ, 1 ≤ C₀ ∧ ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S) (b : ℝ),
      0 < b → b ≤ 1/2 → stickyRate X (2*b) ≤ 8 * stickyRate X b →
        ∀ l : ℕ, C₀ * b^(-6:ℝ) ≤ l → ∀ (s : Time) (x₀ : ℤ) (W : ℝ), W ≤ l →
          X.law {ω | ∃ a e t x c y q, HighPiece X.d (eClocks X ω) (sNoise X ω) s (s + (l:Time)) x₀ W
              (X.speed 0) (3 * (b * l)) a e t x c y q} ≤
            ENNReal.ofReal (Real.exp (-(1.95 * l * stickyRate X b))) ∧
          X.law {ω | ∃ a₁ e₁ t₁ x₁ c₁ y₁ q₁ a₂ e₂ t₂ x₂ c₂ y₂ q₂,
              HighPiece X.d (eClocks X ω) (sNoise X ω) s (s + (l:Time)) x₀ W (X.speed 0)
                (0.995 * (b * l)) a₁ e₁ t₁ x₁ c₁ y₁ q₁ ∧
              HighPiece X.d (eClocks X ω) (sNoise X ω) s (s + (l:Time)) x₀ W (X.speed 0)
                (0.995 * (b * l)) a₂ e₂ t₂ x₂ c₂ y₂ q₂ ∧
              ¬ ∃ v z, Visits X.d (eClocks X ω) (sNoise X ω) a₁ e₁ t₁ x₁ c₁ y₁ q₁ v z ∧
                Visits X.d (eClocks X ω) (sNoise X ω) a₂ e₂ t₂ x₂ c₂ y₂ q₂ v z} ≤
            ENNReal.ofReal (Real.exp (-(1.76 * l * stickyRate X b))) := by
  obtain ⟨C₀,h1,h⟩ := one_marginal hr
  refine ⟨C₀,h1,fun S _ X b hb hb2 hd l hl s x₀ W hW => ?_⟩
  obtain ⟨Q,cQ,hQ⟩ := TopologicalSpace.exists_countable_dense Time
  obtain ⟨k₁,k₂⟩ := h S X b hb hb2 hd l hl Q s x₀ W hW
  have hl0 : (0:ℝ) < l := lt_of_lt_of_le (by positivity) hl
  have hbl : 0 < b * l := mul_pos hb hl0
  refine ⟨(piece_chance X hQ s _ x₀ (by linarith)).trans k₂,
    (pair_chance X hQ cQ s _ x₀ (by linarith)).trans ((pow_le_pow_left₀ zero_le k₁ 2).trans_eq ?_)⟩
  rw [← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_natCast_mul]
  congr 2
  push_cast
  ring

end TetrominoDeposition.Mix
