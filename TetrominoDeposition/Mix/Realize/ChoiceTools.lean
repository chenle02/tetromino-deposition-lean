/-
Le Chen. The part on the cuts: the growth of the scale, the discarded
set of a list, the measurability and the support of the set V, and the visit to the windows in
the units of one radius. After `Exchange/Radii/Discard` and `Visit`. Book, Chapter 19.
-/
module

public import TetrominoDeposition.Mix.Realize.Interface
import TetrominoDeposition.Mix.Determinant.Bulk
import TetrominoDeposition.Mix.Determinant.Spaces
import TetrominoDeposition.Exchange.OptionsScales
import TetrominoDeposition.Exchange.TimesRare
import TetrominoDeposition.Exchange.Radii.Discard
import TetrominoDeposition.Exchange.Radii.Meet

@[expose] public section
noncomputable section

open MeasureTheory Set Filter

namespace TetrominoDeposition.Mix.Realize

open Ages (Diagram)
open Exchange
open Exchange.Radii hiding radius
open Shells
open Shells.Variables (radius indices)

/-! ### Growth -/

/-- The slacks of the cuts are small against any power of the size. -/
lemma cost_beats {c q τ : ℝ} (hc : 0 < c) (hq : 0 < q) (hτ : 0 < τ) : ∀ᶠ n : ℕ in atTop,
    5 * Real.log (2+n) ^ 4 + 5 ≤ τ * (c * ((n:ℝ) ^ (3/4:ℝ)) ^ q) := by
  have he : 0 < 3/4*q/2 := by positivity
  obtain ⟨C, hC, hl⟩ := log_power (4:ℝ) he
  have hk : 0 < τ * c := mul_pos hτ hc
  filter_upwards [hl, eventually_ge_atTop 1,
    (nat_power he).eventually_ge_atTop (5*(C+1)/(τ*c))] with n h1 h2 h3
  have hn : (1:ℝ) ≤ n := by exact_mod_cast h2
  have hn0 : (0:ℝ) < n := by linarith
  have e4 : Real.log (2+n) ^ (4:ℝ) = Real.log (2+n) ^ 4 := by
    exact_mod_cast Real.rpow_natCast (Real.log (2+n)) 4
  rw [e4] at h1
  have h4 : (1:ℝ) ≤ (n:ℝ) ^ (3/4*q/2) := Real.one_le_rpow hn he.le
  have e : ((n:ℝ) ^ (3/4:ℝ)) ^ q = (n:ℝ) ^ (3/4*q/2) * (n:ℝ) ^ (3/4*q/2) := by
    rw [← Real.rpow_mul hn0.le, ← Real.rpow_add hn0]; congr 1; ring
  rw [div_le_iff₀ hk] at h3
  rw [e]
  calc 5 * Real.log (2+n) ^ 4 + 5 ≤ 5*(C+1) * (n:ℝ) ^ (3/4*q/2) := by linarith
    _ ≤ (n:ℝ) ^ (3/4*q/2) * (τ*c) * (n:ℝ) ^ (3/4*q/2) :=
        mul_le_mul_of_nonneg_right h3 (by positivity)
    _ = _ := by ring

/-- The third power of the logarithm is below the fourth, up to a constant. -/
lemma cube_le {x : ℝ} (hx : 0 ≤ x) : 1 + 2*x^3 ≤ 5*x^4 + 5 := by
  rcases le_total x 1 with h | h
  · have := pow_le_one₀ (n := 3) hx h
    have : 0 ≤ x^4 := by positivity
    linarith
  · have := pow_le_pow_right₀ h (show 3 ≤ 4 by norm_num)
    have : 0 ≤ x^4 := by positivity
    linarith

/-! ### The discarded set of one list -/

/-- The pairs left out for one list: the cuts outside the bulk, the event of the options, the event
of the meetings, and the exceptional pairs of the options. -/
def lost (X : Diagram Clock) (ζ ρ : ℝ) (n : ℕ) (E E' : Set Clock) (Z : Set (Cut × Clock)) :
    Set (Cut × Clock) :=
  {z | z.1 ∉ exchangeBulk X ζ ρ n ∨ z.2 ∈ E ∨ z.2 ∈ E' ∨ z ∈ Z}

/-- The bulk of the options is the bulk of the exchange. -/
lemma bulk_same (X : Diagram Clock) (ζ ρ : ℝ) (n : ℕ) :
    stickyBulk X (stickyHor X ζ) n ρ = exchangeBulk X ζ ρ n := by
  ext o
  have h := X.pos
  have e : o.1 ≤ stickyHor X ζ n / 2 ↔ X.α * o.1 ≤ (n:ℝ) ^ (1+ζ) / 2 := by
    rw [stickyHor, div_right_comm, le_div_iff₀ h, mul_comm]
  simp only [stickyBulk, exchangeBulk, bulk, mem_ofPred_eq, e]

lemma lost_small (X : Diagram Clock) {ζ ρ c c' : ℝ} {n : ℕ} (hn : 1 ≤ n) {E E' : Set Clock}
    {Z : Set (Cut × Clock)} (hE : MeasurableSet E) (hE' : MeasurableSet E') (hZ : MeasurableSet Z)
    (h : X.law.real E ≤ (n:ℝ) ^ (-c)) (h' : X.law.real E' ≤ (n:ℝ) ^ (-c'))
    (hz : ∀ᵐ o ∂(cuts X.α (stickyHor X ζ n)).restrict (exchangeBulk X ζ ρ n),
      X.law {ω | (o, ω) ∈ Z ∧ ω ∉ E} = 0) :
    SmallBad X ζ ρ 2 (min c c') n (lost X ζ ρ n E E' Z) := by
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hB := Determinant.sticky_bulk_meas X ζ ρ n
  refine ⟨(hB.compl.preimage measurable_fst).union ((hE.preimage measurable_snd).union
    ((hE'.preimage measurable_snd).union hZ)), E ∪ E', hE.union hE', ?_, ?_⟩
  · have a1 : (n:ℝ) ^ (-c) ≤ (n:ℝ) ^ (-min c c') :=
      Real.rpow_le_rpow_of_exponent_le hn1 (neg_le_neg (min_le_left _ _))
    have a2 : (n:ℝ) ^ (-c') ≤ (n:ℝ) ^ (-min c c') :=
      Real.rpow_le_rpow_of_exponent_le hn1 (neg_le_neg (min_le_right _ _))
    linarith [measureReal_union_le (μ := X.law) E E']
  · refine Measure.ae_smul_measure ?_ _
    filter_upwards [hz, ae_restrict_mem hB] with o h1 h2
    have h3 : X.law {ω | (o, ω) ∈ lost X ζ ρ n E E' Z ∧ ω ∉ E ∪ E'} = 0 := by
      refine measure_mono_null ?_ h1
      rintro ω ⟨g, hω⟩
      rw [mem_union, not_or] at hω
      rcases g with g | g | g | g
      · exact (g h2).elim
      · exact (hω.1 g).elim
      · exact (hω.2 g).elim
      · exact ⟨g, hω.1⟩
    rw [measureReal_def, h3, ENNReal.toReal_zero]
    positivity

/-! ### The set V -/

/-- V is measurable. -/
lemma kept_meas (X : Diagram Clock) {ζ ρ : ℝ} {good : Set Clock}
    (hG : GoodSetP X.law X.N X.B (stickyHor X ζ) good) {bad : Ordered.Offers → Set (Cut × Clock)}
    {n : ℕ} {l : Bool → Ordered.Offers} (hb : ∀ k, MeasurableSet (bad (l k))) :
    MeasurableSet (keptPairs X ζ ρ good bad n l) := by
  have r (k : Bool) := Determinant.regular X ζ hG n (l k)
  have h (k : Bool) : MeasurableSet {q : Cut × Clock | q.1 ∈ exchangeBulk X ζ ρ n ∧
      q ∉ bad (l k) ∧
      0 < ((stickyFamily X (stickyHor X ζ) good).sample n (l k)).weight q.1 q.2} :=
    ((Determinant.sticky_bulk_meas X ζ ρ n).preimage measurable_fst).inter ((hb k).compl.inter
      (measurableSet_lt measurable_const ((r k).price.add (r k).meeting)))
  have e : keptPairs X ζ ρ good bad n l = ⋂ k, (fun z : Pairs => (cutAt z k, clockAt z k)) ⁻¹'
      {q : Cut × Clock | q.1 ∈ exchangeBulk X ζ ρ n ∧ q ∉ bad (l k) ∧
      0 < ((stickyFamily X (stickyHor X ζ) good).sample n (l k)).weight q.1 q.2} := by
    ext z; simp only [mem_iInter]; rfl
  rw [e]
  exact MeasurableSet.iInter fun k => copy_meas k (h k)

/-- The clause `support`: mass is positive only where both copies have weight. -/
lemma kept_support (X : Diagram Clock) {ζ ρ : ℝ} {good : Set Clock}
    (hG : GoodSetP X.law X.N X.B (stickyHor X ζ) good) {bad : Ordered.Offers → Set (Cut × Clock)}
    {n : ℕ} (hn : 1 ≤ n) {l : Bool → Ordered.Offers}
    (hb : ∀ k, ∀ q ∉ bad (l k), q.1 ∈ exchangeBulk X ζ ρ n) (z : Pairs)
    (h0 : (Ordered.rearrange z).1 ∉ bad (l false)) (h1 : (Ordered.rearrange z).2 ∉ bad (l true))
    (hm : 0 < Ordered.mass (Ordered.paired (stickyExperiment X ζ good (bad (l false)) n (l false))
      (stickyExperiment X ζ good (bad (l true)) n (l true))) z) :
    z ∈ keptPairs X ζ ρ good bad n l := by
  have hα := X.pos
  have hd : 0 < X.d := Real.sqrt_pos.2 hα
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hL : 0 < Real.log (2+n) ^ 4 / X.d := div_pos (pow_pos (Real.log_pos (by linarith)) 4) hd
  let s := fun k => (stickyFamily X (stickyHor X ζ) good).sample n (l k)
  have r (k : Bool) : (s k).Regular := Determinant.regular X ζ hG n (l k)
  let x := fun k => X.α * (s k).capped (Real.log (2+n) ^ 4 / X.d) (cutAt z k) (clockAt z k)
  let y := fun k => (s k).meeting (cutAt z k) (clockAt z k)
  have hc : ∀ k, 0 ≤ (s k).capped (Real.log (2+n) ^ 4 / X.d) (cutAt z k) (clockAt z k) :=
    fun k => (r k).capped_nonneg _ _ _ hL
  have hx : ∀ k, 0 ≤ x k := fun k => mul_nonneg hα.le (hc k)
  have hy : ∀ k, 0 ≤ y k := fun k => (r k).meeting_nonneg _ _
  have hxp : ∀ k, x k ≤ (s k).price (cutAt z k) (clockAt z k) := fun k =>
    (mul_le_of_le_one_left (hc k) X.α.2.2).trans ((r k).capped_le _ _ _ hL)
  have hm' : 0 < (x false + y false) * (x true + y true) := hm
  have hp : ∀ k, 0 < x k + y k := by
    have h2 := add_nonneg (hx false) (hy false)
    have h3 := add_nonneg (hx true) (hy true)
    rcases pos_and_pos_or_neg_and_neg_of_mul_pos hm' with h | h
    · intro k; cases k
      exacts [h.1, h.2]
    · linarith [h.1]
  have hk : ∀ k, (cutAt z k, clockAt z k) ∉ bad (l k) := by
    intro k; cases k
    exacts [h0, h1]
  exact fun k => ⟨hb k _ (hk k), hk k, (hp k).trans_le (add_le_add (hxp k) le_rfl)⟩

/-! ### The windows -/

private lemma before_mono {a b : ℝ} (h : a ≤ b) : before a ≤ before b := by
  rcases h.lt_or_eq with h | rfl
  · exact Prod.Lex.toLex_le_toLex.2 (Or.inl h)
  · exact le_rfl

private lemma time_mono {a b : Layer} (h : a ≤ b) : time a ≤ time b := by
  rcases Prod.Lex.le_iff.1 h with h | h
  · exact h.le
  · exact h.1.le

/-- `Stays` at the times -hr and hr, and on [-8r,8r] with 2Λ < D, gives `Catches`. -/
theorem units_catch {U : Units} {s : System} {L D h w Λ : ℝ} (hr : 0 < U.r) (hW : 0 < U.w)
    (h0 : 0 < h) (hh : h ≤ 8) (hD : 2*Λ < D) (h1 : h*U.r ≤ s.cut.1) (h2 : h*U.r ≤ s.rest)
    (H : s.Stays L (8*U.r) (Λ * U.w) (h*U.r) (w * U.w)) :
    (cutWindows U D h w).Catches s L := by
  intro o ho J p c hp hc
  have hhr : 0 < h*U.r := mul_pos h0 hr
  obtain ⟨-, e1, e2⟩ := hp.1
  have hon : ∀ a, IsLayer o a → before (-(h*U.r)) ≤ a → a ≤ before (h*U.r) → p.On o a := by
    intro a ha a1 a2
    refine ⟨ha, ?_, ?_⟩
    · rw [e1]; exact (before_mono (neg_le_neg h1)).trans a1
    · rw [e2]; exact a2.trans (before_mono h2)
  have hle : before (-(h*U.r)) ≤ before (h*U.r) := before_mono (by linarith)
  have key := H o ho J p c hp hc
  have t1 : time (before (-(h*U.r))) = -(h*U.r) := rfl
  have t2 : time (before (h*U.r)) = h*U.r := rfl
  refine ⟨?_, ?_, fun a ha a1 a2 => ?_⟩
  · have := (key _ (hon _ (Or.inl rfl) le_rfl hle)).2 (by rw [t1, abs_neg, abs_of_pos hhr])
    change |_ - (0:ℝ)| ≤ _
    rwa [sub_zero]
  · have := (key _ (hon _ (Or.inl rfl) hle le_rfl)).2 (by rw [t2, abs_of_pos hhr])
    change |_ - (0:ℝ)| ≤ _
    rwa [sub_zero]
  · have b1 : -(h*U.r) ≤ time a := time_mono a1
    have b2 : time a ≤ h*U.r := time_mono a2
    have := (key a (hon a ha a1 a2)).1 ((abs_le.2 ⟨b1, b2⟩).trans (by gcongr))
    change _ < D/2 * U.w
    exact this.trans_lt (mul_lt_mul_of_pos_right (by linarith) hW)

open scoped Classical in
/-- The count of L:mix-many at the fraction 1/50, over the radii of the list. -/
theorem count_fits {Ω : Type*} (E : ℕ → Set Ω) {ρ : ℝ} {n : ℕ} {x : Ω}
    (h : (((indices (1-ρ/2) (1-ρ/4) n).filter fun j => x ∈ E j).card : ℝ) ≤
      1/50 * (indices (1-ρ/2) (1-ρ/4) n).card) :
    50 * Ordered.failures (fun i : Fin (Ordered.dyadicCount n ρ) => E (level ρ n i)) x ≤
      Ordered.dyadicCount n ρ := by
  rw [failures_card, ← indices_card]
  have : (50:ℝ) * ((indices (1-ρ/2) (1-ρ/4) n).filter fun j => x ∈ E j).card ≤
      (indices (1-ρ/2) (1-ρ/4) n).card := by linarith
  exact_mod_cast this

/-- At C₀ = 4 and c₀ = 1/4 the lists of the near cuts are the allowed lists. -/
theorem lists_iff (n W g : ℝ) (l : Ordered.Offers) :
    CutLists 4 (1/4) n W g l ↔ l.allowed n W g := by
  unfold CutLists Ordered.Offers.allowed
  have e : 1 / 4 * n ^ (-g) * W = n ^ (-g) * W / 4 := by ring
  rw [e]

end TetrominoDeposition.Mix.Realize
