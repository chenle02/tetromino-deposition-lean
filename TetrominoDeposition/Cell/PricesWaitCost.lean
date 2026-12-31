/-
Le Chen. The wait count, last part (5): the time at which the line has a tie with a launch
beside the cut is small, for all prices together, if the launch time is short. Book, Chapter
15.
-/
module

public import TetrominoDeposition.Cell.PricesWaitLine
public import TetrominoDeposition.Cell.PricesWaitTests
public import TetrominoDeposition.Cell.PricesWaitGate
public import TetrominoDeposition.Cell.RedrawClosure
public import TetrominoDeposition.Cell.PriceCountClosure
public import TetrominoDeposition.Cell.IncrementSupplyClosure

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal

namespace TetrominoDeposition.Cell

open Graphical SpatialTest IncrementSupply

universe u

namespace Competition

section Line

variable {m : Counts} {B : Bits} {s t Δ : Time} {y a : ℤ}

/-- A tie of the line is a contact, at the difference of the two remaining scores. -/
lemma tie_contact {h : ℝ} (g : lineTie m B t s y a Δ)
    (hd : |rest m (marks B) s (cut m (marks B) t s y a + 1) -
      rest m (marks B) s (cut m (marks B) t s y a)| ≤ h) : Contact m (marks B) t s y a h := by
  obtain ⟨⟨c,h₀,h₁,hb⟩,-⟩ := g
  rw [abs_le] at hd
  unfold Contact total
  dsimp only
  rw [h₀, h₁, hb, ← WithBot.coe_add, ← WithBot.coe_add, WithBot.coe_le_coe, WithBot.coe_le_coe]
  constructor
  · have := max_le (a := rest m (marks B) s (cut m (marks B) t s y a))
      (b := rest m (marks B) s (cut m (marks B) t s y a + 1))
      (c := rest m (marks B) s (cut m (marks B) t s y a) + h) (by linarith) (by linarith)
    linarith
  · have := max_le (a := rest m (marks B) s (cut m (marks B) t s y a))
      (b := rest m (marks B) s (cut m (marks B) t s y a + 1))
      (c := rest m (marks B) s (cut m (marks B) t s y a + 1) + h) (by linarith) (by linarith)
    linarith

end Line

/-- A number above 4·2^L lies between 2·2^j and 4·2^j for some j ≥ L. -/
lemma dyadic_level {d : ℝ} {L : ℕ} (hd : 4 * (2:ℝ)^L < d) :
    ∃ e : ℕ, 2 * (2:ℝ)^(L+e) < d ∧ d ≤ 4 * (2:ℝ)^(L+e) := by
  classical
  have hex : ∃ e : ℕ, d ≤ 4 * (2:ℝ)^(L+e) := by
    obtain ⟨e,he⟩ := pow_unbounded_of_one_lt d (by norm_num : (1:ℝ) < 2)
    have : (2:ℝ)^e ≤ 2^(L+e) := pow_le_pow_right₀ (by norm_num) (by omega)
    have : (0:ℝ) < 2^(L+e) := by positivity
    exact ⟨e,by linarith⟩
  refine ⟨Nat.find hex,?_,Nat.find_spec hex⟩
  obtain ⟨j,hj⟩ : ∃ j, Nat.find hex = j + 1 := by
    refine Nat.exists_eq_succ_of_ne_zero fun h => ?_
    have := Nat.find_spec hex
    rw [h, add_zero] at this
    linarith
  have := Nat.find_min hex (m := j) (by omega)
  rw [hj, ← add_assoc, pow_succ]
  push Not at this
  linarith

/-- The cost of the failures at the radius 2^m. -/
def failCost {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω) (N : Ω → Counts) (M : Ω → Bits)
    (t s : Time) (y a : ℤ) (A D c' β : ℝ) (m : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal A * ∑' l : ℕ, (if 1/4 * (4 * (2:ℝ)^m) ≤ (2:ℝ)^l then
    ENNReal.ofReal (Real.exp (-c' * (2:ℝ)^((l:ℝ) * β))) else 0) *
      μ {ω | Contact (N ω) (marks (M ω)) t s y a (D * 2^l)}

section Law

variable {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {N : Ω → Counts} {M : Ω → Bits} {α : unitInterval} {s t Δ : Time} {n : ℕ}

/-- The chance of a tie with a launch beside the cut, at one price and one time. -/
theorem tie_bound (hc : MarkedClocks α μ N M) (hst : s ≤ t) (hn : 1 ≤ n) (a : ℤ)
    {om K C c A D c' : ℝ} (hK : 2 ≤ K) (hCK : C ≤ K)
    (hcost : ∀ (i : ℤ) (h : ℝ), 1 ≤ h →
      ∀ (lev : ℕ → ℕ) (u : ℕ → Time) (z : ℕ → ℤ) (G F : ℕ → Set ClockField),
        Redraw.TestList μ N M s i om (1/4) K c h lev u z G F →
        ∀ G₀ : Set ClockField, MeasurableSet G₀ →
          μ (Redraw.gate N M s G₀ ∩ Redraw.counted N M t s n a i h ∩
              {w | fieldOf (N w) (M w) ∈ Redraw.failed s G F}) ≤
            ENNReal.ofReal A * ∑' l : ℕ, (if 1/4 * h ≤ (2:ℝ)^l then
              ENNReal.ofReal (Real.exp (-c' * (2:ℝ)^((l:ℝ) * (1-om)))) *
                μ (Redraw.gate N M s G₀ ∩ Redraw.counted N M t s n a i (D * 2^l)) else 0))
    (hcov : ∀ (ζ : ℤ) (ρ : ℕ), 1 ≤ ρ → ∃ Ψ : ℕ → Set ClockField,
      (∀ e, IsLocal (box s ((2:ℝ)^e * ρ).toNNReal ζ ((2:ℝ)^e * ρ)) (Ψ e)) ∧
      (∀ᵐ ω ∂μ, (∃ j : ℤ, |j - ζ| ≤ ρ ∧
          2 * (ρ:ℝ) < |rest (N ω) (marks (M ω)) s j - rest (N ω) (marks (M ω)) s ζ|) →
        ∃ e, fieldOf (N ω) (M ω) ∈ Ψ e) ∧
      ∀ e, μ.real {ω | fieldOf (N ω) (M ω) ∈ Ψ e} ≤ C * Real.exp (-(c * ((2:ℝ)^e * ρ)^(1-om))))
    (L : ℕ) (h1 : Δ ≤ 1) (hp : 6*(Δ:ℝ) ≤ Real.exp (-(c * (2:ℝ)^((L:ℝ) * (1-om))))) :
    μ {ω | lineTie (N ω) (M ω) t s n a Δ} ≤
      failCost μ N M t s n a A D c' (1-om) L +
        ∑' e : ℕ, failCost μ N M t s n a A D c' (1-om) (L+e) := by
  let k := fun ω => cut (N ω) (marks (M ω)) t s n a
  let d := fun ω => |rest (N ω) (marks (M ω)) s (k ω + 1) - rest (N ω) (marks (M ω)) s (k ω)|
  have hy : (1:ℤ) ≤ n := by exact_mod_cast hn
  have h4 : ∀ m : ℕ, (1:ℝ) ≤ 4 * 2^m := fun m => by
    have : (1:ℝ) ≤ 2^m := one_le_pow₀ (by norm_num)
    linarith
  have key : ∀ (m : ℕ) (E : Set Ω) (lev : ℤ → ℕ → ℕ) (G F : ℤ → ℕ → Set ClockField),
      (∀ i, Redraw.TestList μ N M s i om (1/4) K c (4*2^m) (lev i) (fun _ => 0) (fun _ => 0)
        (G i) (F i)) →
      (∀ᵐ ω ∂μ, ω ∈ E → Contact (N ω) (marks (M ω)) t s n a (4*2^m) ∧
        fieldOf (N ω) (M ω) ∈ Redraw.failed s (G (k ω)) (F (k ω))) →
      μ E ≤ failCost μ N M t s n a A D c' (1-om) m := by
    intro m E lev G F hT hE
    refine (cost_sites hc hst hy (W := fun l : ℕ =>
      ENNReal.ofReal (Real.exp (-c' * (2:ℝ)^((l:ℝ) * (1-om)))))
      (fun i => hcost i _ (h4 m) _ _ _ _ _ (hT i)) hE).trans (le_of_eq ?_)
    unfold failCost
    simp only [ite_mul, zero_mul]
  have hsub : {ω | lineTie (N ω) (M ω) t s n a Δ} ⊆
      {ω | lineTie (N ω) (M ω) t s n a Δ ∧ d ω ≤ 4*2^L} ∪
      ⋃ e : ℕ, {ω | lineTie (N ω) (M ω) t s n a Δ ∧ 2*2^(L+e) < d ω ∧ d ω ≤ 4*2^(L+e)} := by
    intro ω hω
    rcases le_or_gt (d ω) (4*2^L) with h|h
    · exact Or.inl ⟨hω,h⟩
    · obtain ⟨e,he⟩ := dyadic_level h
      exact Or.inr (mem_iUnion.2 ⟨e,hω,he⟩)
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans (add_le_add ?_
    ((measure_iUnion_le _).trans (tsum_le_tsum fun e => ?_))))
  · refine key L _ _ _ _ (fun i => launch_list hc hK L h1 hp s i) (ae_of_all _ ?_)
    rintro ω ⟨hω,hd⟩
    exact ⟨tie_contact hω hd,launch_failed s Δ _ hω.2⟩
  · have hρ : 1 ≤ 2^(L+e) := Nat.one_le_two_pow
    choose Ψ hl hae hpr using fun ζ : ℤ => hcov ζ (2^(L+e)) hρ
    refine key (L+e) _ _ _ _ (fun i => range_list (by linarith) hCK (L+e) s i (hl i) (hpr i)) ?_
    filter_upwards [ae_all_iff.2 hae] with ω hω h
    obtain ⟨hT,hlo,hhi⟩ := h
    refine ⟨tie_contact hT hhi,?_⟩
    obtain ⟨e',he'⟩ := hω (k ω) ⟨k ω + 1,by
      rw [add_sub_cancel_left, abs_one]; exact_mod_cast hρ,by push_cast; exact hlo⟩
    exact ⟨e',mem_univ _,he'⟩

/-- The costs over all prices and times are contact times. -/
lemma cost_time (hc : MarkedClocks α μ N M) (hn : 1 ≤ n) (A D c' β : ℝ) (m : ℕ) :
    ∑' a : ℤ, ∫⁻ s in Ioc (0:ℝ) t, failCost μ N M t s.toNNReal n a A D c' β m =
      ENNReal.ofReal A * ∑' l : ℕ, (if 1/4 * (4 * (2:ℝ)^m) ≤ (2:ℝ)^l then
        ENNReal.ofReal (Real.exp (-c' * (2:ℝ)^((l:ℝ) * β))) else 0) *
          contactTime μ N M t n 0 (D * 2^l) := by
  have hm := fun (a : ℤ) (l : ℕ) => PriceCounts.contact_time_meas hc t hn a (D * 2^l)
  unfold failCost
  have e : ∀ a : ℤ, ∫⁻ s in Ioc (0:ℝ) t, ENNReal.ofReal A * ∑' l : ℕ,
      (if 1/4 * (4 * (2:ℝ)^m) ≤ (2:ℝ)^l then
        ENNReal.ofReal (Real.exp (-c' * (2:ℝ)^((l:ℝ) * β))) else 0) *
        μ {ω | Contact (N ω) (marks (M ω)) t s.toNNReal n a (D * 2^l)} =
      ENNReal.ofReal A * ∑' l : ℕ, (if 1/4 * (4 * (2:ℝ)^m) ≤ (2:ℝ)^l then
        ENNReal.ofReal (Real.exp (-c' * (2:ℝ)^((l:ℝ) * β))) else 0) *
        ∫⁻ s in Ioc (0:ℝ) t, μ {ω | Contact (N ω) (marks (M ω)) t s.toNNReal n a (D * 2^l)} := by
    intro a
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_tsum fun l => (hm a l).const_mul _]
    congr 1
    exact tsum_congr fun l => lintegral_const_mul'' _ (hm a l)
  simp only [e]
  rw [ENNReal.tsum_mul_left, tsum_comm]
  congr 1
  refine tsum_congr fun l => ?_
  rw [ENNReal.tsum_mul_left]
  congr 1
  unfold contactTime
  refine tsum_congr fun a => ?_
  simp [IncrementSupply.weight]

lemma cost_meas (hc : MarkedClocks α μ N M) (hn : 1 ≤ n) (a : ℤ) (A D c' β : ℝ) (m : ℕ) :
    AEMeasurable (fun s : ℝ => failCost μ N M t s.toNNReal n a A D c' β m)
      (volume.restrict (Ioc (0:ℝ) t)) := by
  unfold failCost
  exact (AEMeasurable.tsum fun l =>
    (PriceCounts.contact_time_meas hc t hn a (D * 2^l)).const_mul _).const_mul _

end Law

lemma geometric_ofReal {S : ℝ} (hS : 0 ≤ S) :
    ∑' l : ℕ, ENNReal.ofReal (S * (1/2)^l) = ENNReal.ofReal (2*S) := by
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun l => by positivity)
    (summable_geometric_two.mul_left S), tsum_mul_left, tsum_geometric_two, mul_comm]

/-- The terms from the radius 2^m on. -/
lemma cost_tail {S : ℝ} (hS : 0 ≤ S) {W J : ℕ → ℝ≥0∞}
    (h : ∀ l, W l * J l ≤ ENNReal.ofReal (S / 8^l)) (m : ℕ) :
    ∑' l : ℕ, (if 1/4 * (4 * (2:ℝ)^m) ≤ (2:ℝ)^l then W l else 0) * J l ≤
      ENNReal.ofReal (2*S * (1/2)^m) := by
  have e : 2*S * (1/2:ℝ)^m = 2 * (S * (1/2)^m) := by ring
  rw [e, ← geometric_ofReal (by positivity)]
  refine tsum_le_tsum fun l => ?_
  dsimp only
  split_ifs with hl
  · refine (h l).trans (ENNReal.ofReal_le_ofReal ?_)
    have hml : m ≤ l := by
      rw [← mul_assoc, show (1/4:ℝ)*4 = 1 by norm_num, one_mul] at hl
      exact (pow_le_pow_iff_right₀ (by norm_num : (1:ℝ) < 2)).1 hl
    have h₁ : (1/2:ℝ)^l ≤ (1/2)^m := pow_le_pow_of_le_one (by norm_num) (by norm_num) hml
    have h₂ : (1/4:ℝ)^l ≤ (1/2)^l := pow_le_pow_left₀ (by norm_num) (by norm_num) l
    have h₃ : S / 8^l = S * (1/4)^l * (1/2)^l := by
      rw [mul_assoc, ← mul_pow, div_eq_mul_inv, ← inv_pow]; norm_num
    rw [h₃]
    gcongr
    exact h₂.trans h₁
  · simp

/-- The time near a tie with a launch beside the cut is small, uniformly in the
age and the distance, for all prices together. -/
theorem wait_cost {α : unitInterval} (hR : RangeCover.{u} α) (hJ : PricedContacts.{u} α)
    {ε : ℝ} (hε : 0 < ε) : ∃ Δ : Time, 0 < Δ ∧ Δ ≤ 1 ∧
      ∀ (Ω : Type u) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (N : Ω → Counts) (M : Ω → Bits), MarkedClocks α μ N M →
        ∀ t : Time, 1 ≤ (t:ℝ) → ∀ n : ℕ, 1 ≤ n →
          ∑' a : ℤ, ∫⁻ s in Ioc (0:ℝ) t, μ {ω | lineTie (N ω) (M ω) t s.toNNReal n a Δ} ≤
            ENNReal.ofReal ε := by
  obtain ⟨lam,Cj,hl0,hl1,hJ⟩ := hJ
  obtain ⟨C,c,hC,hcpos,hcov⟩ := hR (lam/2) (by linarith) (by linarith)
  obtain ⟨A,D,c',hA,hD,-,hc',hcost⟩ := redrawCost_of_range α hR (lam/2) (by linarith) (by linarith)
    (1/4) (max C 2) c (by norm_num) (le_max_of_le_right (by norm_num)) hcpos
  obtain ⟨Q,hQ,hser⟩ := IncrementSupply.series_bound hc' (show 0 < 1 - lam/2 by linarith)
    (show 1 - lam < 1 - lam/2 by linarith) (Cj 0) (show 0 ≤ D by linarith)
  obtain ⟨S,hS⟩ : ∃ S, S = |Cj 0| * Q := ⟨_,rfl⟩
  have hS0 : 0 ≤ S := by rw [hS]; positivity
  obtain ⟨L,hL⟩ := exists_pow_lt_of_lt_one (show 0 < ε/(6*A*S+1) by positivity)
    (by norm_num : (1/2:ℝ) < 1)
  rw [lt_div_iff₀ (by positivity)] at hL
  obtain ⟨x,hx⟩ : ∃ x, x = Real.exp (-(c * (2:ℝ)^((L:ℝ) * (1-lam/2)))) := ⟨_,rfl⟩
  have hx0 : 0 < x := by rw [hx]; exact Real.exp_pos _
  have hx1 : x ≤ 1 := by
    rw [hx, Real.exp_le_one_iff, neg_nonpos]; positivity
  refine ⟨(x/6).toNNReal,Real.toNNReal_pos.2 (by positivity),Real.toNNReal_le_one.2 (by linarith),
    fun Ω _ μ _ N M hc t ht n hn => ?_⟩
  have hterm : ∀ l : ℕ, ENNReal.ofReal (Real.exp (-c' * (2:ℝ)^((l:ℝ) * (1-lam/2)))) *
      contactTime μ N M t n 0 (D * 2^l) ≤ ENNReal.ofReal (S / 8^l) := by
    intro l
    have h1 : 1 ≤ D * 2^l := one_le_mul_of_one_le_of_one_le hD (one_le_pow₀ (by norm_num))
    refine (mul_le_mul' le_rfl (hJ Ω μ N M hc t ht n hn 0 _ h1)).trans ?_
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
    refine ENNReal.ofReal_le_ofReal ?_
    have hsc : FlatIncrements.scale μ N M t n 0 = 1 := by simp [FlatIncrements.scale]
    rw [hsc, mul_one, le_div_iff₀ (by positivity), hS]
    calc _ = Cj 0 * ((8:ℝ)^l * (Real.exp (-c' * (2:ℝ)^((l:ℝ) * (1-lam/2))) *
          Real.exp (Cj 0 * (D * 2^l)^(1-lam)))) := by ring
      _ ≤ |Cj 0| * ((8:ℝ)^l * (Real.exp (-c' * (2:ℝ)^((l:ℝ) * (1-lam/2))) *
          Real.exp (Cj 0 * (D * 2^l)^(1-lam)))) := by gcongr; exact le_abs_self _
      _ ≤ _ := by gcongr; exact hser l
  have hcostm : ∀ m, ∑' a : ℤ, ∫⁻ s in Ioc (0:ℝ) t,
      failCost μ N M t s.toNNReal n a A D c' (1-lam/2) m ≤
        ENNReal.ofReal (A * (2*S * (1/2)^m)) := by
    intro m
    rw [cost_time hc hn, ENNReal.ofReal_mul (by linarith)]
    exact mul_le_mul' le_rfl (cost_tail hS0 hterm m)
  calc ∑' a : ℤ, ∫⁻ s in Ioc (0:ℝ) t,
        μ {ω | lineTie (N ω) (M ω) t s.toNNReal n a (x/6).toNNReal}
      ≤ ∑' a : ℤ, ∫⁻ s in Ioc (0:ℝ) t, (failCost μ N M t s.toNNReal n a A D c' (1-lam/2) L +
          ∑' e : ℕ, failCost μ N M t s.toNNReal n a A D c' (1-lam/2) (L+e)) := by
        refine tsum_le_tsum fun a => setLIntegral_mono' measurableSet_Ioc fun s hs => ?_
        have hst : s.toNNReal ≤ t := Real.toNNReal_le_iff_le_coe.2 hs.2
        refine tie_bound hc hst hn a (le_max_right C 2) (le_max_left C 2)
          (fun i h hh lev u z G F hT G₀ hG => hcost Ω μ N M hc t s.toNNReal
            (Real.toNNReal_pos.2 hs.1) hst n hn a i h hh lev u z G F hT G₀ hG)
          (fun ζ ρ hρ => ?_) L (Real.toNNReal_le_one.2 (by linarith)) ?_
        · obtain ⟨Ψ,h₁,h₂⟩ := hcov s.toNNReal ζ ρ hρ
          exact ⟨Ψ,h₁,h₂ Ω μ N M hc⟩
        · rw [Real.coe_toNNReal _ (by positivity), ← hx]; linarith
    _ = (∑' a : ℤ, ∫⁻ s in Ioc (0:ℝ) t, failCost μ N M t s.toNNReal n a A D c' (1-lam/2) L) +
          ∑' e : ℕ, ∑' a : ℤ, ∫⁻ s in Ioc (0:ℝ) t,
            failCost μ N M t s.toNNReal n a A D c' (1-lam/2) (L+e) := by
        rw [tsum_comm (ι := ℕ), ← tsum_add]
        refine tsum_congr fun a => ?_
        rw [lintegral_add_left' (cost_meas hc hn a A D c' _ L),
          lintegral_tsum fun e => cost_meas hc hn a A D c' _ (L+e)]
    _ ≤ ENNReal.ofReal (A * (2*S * (1/2)^L)) +
          ∑' e : ℕ, ENNReal.ofReal (A * (2*S * (1/2)^L) * (1/2)^e) := by
        refine add_le_add (hcostm L) (tsum_le_tsum fun e => (hcostm (L+e)).trans_eq ?_)
        congr 1
        rw [pow_add]; ring
    _ = ENNReal.ofReal (6*A*S * (1/2)^L) := by
        rw [geometric_ofReal (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; ring
    _ ≤ ENNReal.ofReal ε := by
        refine ENNReal.ofReal_le_ofReal ?_
        have : (0:ℝ) < (1/2)^L := by positivity
        nlinarith

end Competition

end TetrominoDeposition.Cell
