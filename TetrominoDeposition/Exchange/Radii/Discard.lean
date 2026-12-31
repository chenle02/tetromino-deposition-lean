/-
Le Chen. The discarded set of one copy: the cuts outside the bulk, the events of the
clocks of X07 and X08 and their null sets of pairs. The set V is measurable. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Exchange.Radii.ChoiceTarget
import TetrominoDeposition.Exchange.OptionsClosure
import TetrominoDeposition.Exchange.TimesBulk

@[expose] public section
noncomputable section

open MeasureTheory Set Filter

namespace TetrominoDeposition.Exchange.Radii

open Shells

/-- One choice of the two sets for all sizes and lists. -/
lemma pick {ι A A' : Type*} {p : ℕ → ι → Prop} {Q : ℕ → ι → Set A → Set A' → Prop}
    (h : ∀ᶠ n in atTop, ∀ l, p n l → ∃ E Z, Q n l E Z) :
    ∃ (E : ℕ → ι → Set A) (Z : ℕ → ι → Set A'), ∀ᶠ n in atTop, ∀ l, p n l →
      Q n l (E n l) (Z n l) := by
  refine ⟨fun n l => (Classical.epsilon fun a : Set A × Set A' => Q n l a.1 a.2).1,
    fun n l => (Classical.epsilon fun a : Set A × Set A' => Q n l a.1 a.2).2,
    h.mono fun n hn l hl => ?_⟩
  obtain ⟨E, Z, hq⟩ := hn l hl
  exact Classical.epsilon_spec (p := fun a : Set A × Set A' => Q n l a.1 a.2) ⟨(E, Z), hq⟩

/-- The pairs left out in one copy. -/
def gone (F : Family Clock) (ρ : ℝ) (n : ℕ) (E E' : Set Clock) (Z Z' : Set (Cut × Clock)) :
    Set (Cut × Clock) :=
  {z | z.1 ∉ bulk n (F.N n) ρ ∨ z.2 ∈ E ∨ z.2 ∈ E' ∨ z ∈ Z ∨ z ∈ Z'}

/-- What X07 and X08 say about their sets, at one size and list. -/
def Small (F : Family Clock) (μ : Measure Clock) (ρ c K : ℝ) (n : ℕ) (E : Set Clock)
    (Z : Set (Cut × Clock)) : Prop :=
  MeasurableSet E ∧ μ E ≤ ENNReal.ofReal (K * (n : ℝ) ^ (-c)) ∧ MeasurableSet Z ∧
    ∀ᵐ o ∂(F.ν n).restrict (bulk n (F.N n) ρ), μ {ω | (o,ω) ∈ Z ∧ ω ∉ E} = 0

variable {F : Family Clock} {μ : Measure Clock} {ρ c c' K K' : ℝ}

lemma gone_meas {n : ℕ} {E E' : Set Clock} {Z Z' : Set (Cut × Clock)}
    (h : Small F μ ρ c K n E Z) (h' : Small F μ ρ c' K' n E' Z') :
    MeasurableSet (gone F ρ n E E' Z Z') :=
  ((bulk_meas _ _ _).compl.preimage measurable_fst).union
    ((h.1.preimage measurable_snd).union
      ((h'.1.preimage measurable_snd).union (h.2.2.1.union h'.2.2.1)))

theorem gone_discarded {E E' : ℕ → Ordered.Offers → Set Clock}
    {Z Z' : ℕ → Ordered.Offers → Set (Cut × Clock)} (hc : 0 < c) (hc' : 0 < c') (hK : 0 < K)
    (hK' : 0 < K')
    (h : ∀ᶠ n : ℕ in atTop, ∀ l : Ordered.Offers, l.allowed n (F.W n) F.g →
      Small F μ ρ c K n (E n l) (Z n l))
    (h' : ∀ᶠ n : ℕ in atTop, ∀ l : Ordered.Offers, l.allowed n (F.W n) F.g →
      Small F μ ρ c' K' n (E' n l) (Z' n l)) :
    F.Discarded μ ρ fun n l => gone F ρ n (E n l) (E' n l) (Z n l) (Z' n l) := by
  refine ⟨min c c', K+K', lt_min hc hc', by positivity, ?_⟩
  filter_upwards [h, h', eventually_ge_atTop 1] with n h1 h2 hn l hl
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have a1 := h1 l hl
  have a2 := h2 l hl
  have low : ∀ {a k : ℝ}, 0 < k → min c c' ≤ a →
      ENNReal.ofReal (k * (n:ℝ)^(-a)) ≤ ENNReal.ofReal (k * (n:ℝ)^(-min c c')) :=
    fun hk ha => ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)) hk.le)
  refine ⟨gone_meas a1 a2, E n l ∪ E' n l, a1.1.union a2.1,
    union_power hK.le hK'.le (by positivity) (a1.2.1.trans (low hK (min_le_left _ _)))
      (a2.2.1.trans (low hK' (min_le_right _ _))), ?_⟩
  filter_upwards [a1.2.2.2, a2.2.2.2, ae_restrict_mem (bulk_meas _ _ _)] with o b1 b2 b3
  refine le_of_eq_of_le (measure_mono_null ?_ (measure_union_null b1 b2)) bot_le
  rintro ω ⟨g, hω⟩
  rw [mem_union, not_or] at hω
  rcases g with g | g | g | g | g
  · exact (g b3).elim
  · exact (hω.1 g).elim
  · exact (hω.2 g).elim
  · exact Or.inl ⟨g, hω.1⟩
  · exact Or.inr ⟨g, hω.2⟩

lemma copy_meas (k : Bool) : Measurable fun z : Pairs => (cutAt z k, clockAt z k) := by
  cases k
  · exact measurable_fst.fst.prodMk measurable_snd.fst
  · exact measurable_fst.snd.prodMk measurable_snd.snd

/-- V is measurable. -/
lemma undiscarded_meas {bad : ℕ → Ordered.Offers → Set (Cut × Clock)} {n : ℕ}
    {l : Bool → Ordered.Offers} (hF : ∀ n l, (F.sample n l).Regular)
    (hb : ∀ k, MeasurableSet (bad n (l k))) : MeasurableSet (undiscarded F bad ρ n l) := by
  have h (k : Bool) : MeasurableSet {q : Cut × Clock | q.1 ∈ bulk n (F.N n) ρ ∧
      q ∉ bad n (l k) ∧ 0 < (F.sample n (l k)).weight q.1 q.2} :=
    ((bulk_meas _ _ _).preimage measurable_fst).inter ((hb k).compl.inter
      (measurableSet_lt measurable_const ((hF n (l k)).price.add (hF n (l k)).meeting)))
  have e : undiscarded F bad ρ n l = ⋂ k, (fun z : Pairs => (cutAt z k, clockAt z k)) ⁻¹'
      {q : Cut × Clock | q.1 ∈ bulk n (F.N n) ρ ∧
      q ∉ bad n (l k) ∧ 0 < (F.sample n (l k)).weight q.1 q.2} := by
    ext z; simp only [mem_iInter]; rfl
  rw [e]
  exact MeasurableSet.iInter fun k => copy_meas k (h k)

/-- The clause `support`: mass is positive only where both copies have weight. -/
lemma undiscarded_support {bad : ℕ → Ordered.Offers → Set (Cut × Clock)} {b₀ : ℝ} {n : ℕ}
    {l : Bool → Ordered.Offers} (hF : ∀ n l, (F.sample n l).Regular)
    (hL : 0 < Real.log (2+n) ^ b₀)
    (hb : ∀ k, ∀ q ∉ bad n (l k), q.1 ∈ bulk n (F.N n) ρ) (z : Pairs)
    (h0 : (Ordered.rearrange z).1 ∉ bad n (l false))
    (h1 : (Ordered.rearrange z).2 ∉ bad n (l true))
    (hm : 0 < Ordered.mass (Ordered.paired (F.experiment μ b₀ bad n (l false))
      (F.experiment μ b₀ bad n (l true))) z) : z ∈ undiscarded F bad ρ n l := by
  let s := fun k => F.sample n (l k)
  let x := fun k => (s k).capped (Real.log (2+n) ^ b₀) (cutAt z k) (clockAt z k)
  let y := fun k => (s k).meeting (cutAt z k) (clockAt z k)
  have hx : ∀ k, 0 ≤ x k := fun k => (hF n (l k)).capped_nonneg _ _ _ hL
  have hy : ∀ k, 0 ≤ y k := fun k => (hF n (l k)).meeting_nonneg _ _
  have hxp : ∀ k, x k ≤ (s k).price (cutAt z k) (clockAt z k) :=
    fun k => (hF n (l k)).capped_le _ _ _ hL
  have hm' : 0 < (x false + y false) * (x true + y true) := hm
  have hp : ∀ k, 0 < x k + y k := by
    have h2 := add_nonneg (hx false) (hy false)
    have h3 := add_nonneg (hx true) (hy true)
    rcases pos_and_pos_or_neg_and_neg_of_mul_pos hm' with h | h
    · intro k; cases k
      exacts [h.1, h.2]
    · linarith [h.1]
  have hn : ∀ k, (cutAt z k, clockAt z k) ∉ bad n (l k) := by
    intro k; cases k
    exacts [h0, h1]
  exact fun k => ⟨hb k _ (hn k), hn k, (hp k).trans_le (add_le_add (hxp k) le_rfl)⟩

end TetrominoDeposition.Exchange.Radii
