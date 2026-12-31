/-
Le Chen. The price cap: at almost every cut of positive weight the price is at most
16(2+J)², the meetings are at most two and the site is reached. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Exchange.WitnessInsert
public import TetrominoDeposition.Exchange.WitnessTarget

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Classical

namespace TetrominoDeposition.Exchange.Weights

open Shells PriceSample PriceTable
open Graphical (Counts good Time ring)
open Ages.Insert (addRing addBit)

/-- The rings of a regular record are countable. -/
lemma rings_countable {n : Counts} (hn : good n) : {t : Time | ∃ a, ring n a t}.Countable := by
  have h : {t : Time | ∃ a, ring n a t} = ⋃ a : ℤ, ⋃ m : ℕ, {t | t ≤ (m:Time) ∧ ring n a t} := by
    ext t
    simp only [mem_ofPred_eq,mem_iUnion]
    constructor
    · rintro ⟨a,ha⟩
      obtain ⟨m,hm⟩ := exists_nat_ge t
      exact ⟨a,m,hm,ha⟩
    · rintro ⟨a,-,-,ha⟩
      exact ⟨a,ha⟩
  rw [h]
  exact countable_iUnion fun a => countable_iUnion fun m => ((hn.1 a).2.2.2.1 m).countable

/-- Almost every cut lies inside the horizon and avoids every launch. -/
lemma cut_ae {n : Counts} (hn : good n) (α N : ℝ) :
    ∀ᵐ o ∂cuts α N, 0 < o.1 ∧ o.1 < N ∧ ∀ a, ¬ring n a (N-o.1).toNNReal := by
  have hc : {t : ℝ | t < N ∧ ∃ a, ring n a (N-t).toNNReal}.Countable := by
    refine ((rings_countable hn).image fun u : Time => N-(u:ℝ)).mono ?_
    rintro t ⟨h1,h2⟩
    exact ⟨_,h2,by simp only [Real.coe_toNNReal _ (sub_nonneg.mpr h1.le)]; ring⟩
  have h1 : ∀ᵐ t ∂(ENNReal.ofReal α • volume.restrict (Ioo 0 N) : Measure ℝ),
      0 < t ∧ t < N ∧ ∀ a, ¬ring n a (N-t).toNNReal := by
    refine Measure.ae_smul_measure ?_ _
    filter_upwards [ae_restrict_mem measurableSet_Ioo,
      ae_restrict_of_ae (hc.ae_notMem volume)] with t ht h2
    exact ⟨ht.1,ht.2,fun a ha => h2 ⟨ht.2,a,ha⟩⟩
  exact Measure.quasiMeasurePreserving_fst.ae h1

variable {n : Counts} {b : Cell.Bits} {N : ℝ} {l : Ordered.Offers} {o : Cut}

/-- An inserted meeting has its first arrival at z. -/
lemma meeting_arrival (hn : good n) {r hor : Time} (hr : 0 < r) (hrh : r < hor)
    (hq : ∀ a, ¬ring n a r) {z₀ : ℤ}
    (hA : posA (addRing z₀ r n) (addBit z₀ (n z₀ r) true b) hor l r = o.2) :
    dA n b r hor l o.2 ≠ ⊥ := by
  intro e
  have hg := InsertChain.good_addRing (z := z₀) hn hr hq
  obtain ⟨h1,-⟩ := rightmost hg hrh.le hA
  rw [dA_insert hn,e,WithBot.bot_add] at h1
  exact mABot_ne_bot_of_good hg l h1.symm

/-- Positive meeting count: one of the two insertions gives a meeting. -/
lemma meeting_cases {hor : Time} (h : 0 < meetCount n b hor N l o) :
    ∃ z₀, (z₀ = o.2 ∨ z₀ = o.2+1) ∧ insEvent n b hor N l o z₀ := by
  by_contra hc
  push Not at hc
  have h1 := hc _ (.inl rfl)
  have h2 := hc _ (.inr rfl)
  simp [meetCount,h1,h2] at h

lemma meeting_le {hor : Time} : meetCount n b hor N l o ≤ 2 := by
  unfold meetCount
  split_ifs <;> norm_num

/-- A positive price integral has a price. -/
lemma price_nonempty {r hor : Time}
    (h : 0 < ∫ bp in priceSet n b r hor l o, priceInt n b r hor l o bp) :
    (priceSet n b r hor l o).Nonempty := by
  by_contra hc
  rw [not_nonempty_iff_eq_empty] at hc
  rw [hc,Measure.restrict_empty,integral_zero_measure] at h
  exact lt_irrefl _ h

/-- A cut with weight has an arrival of the list at z. -/
lemma weight_arrival (hn : good n) (h0 : 0 < o.1) (h1 : o.1 < N)
    (hq : ∀ a, ¬ring n a (N-o.1).toNNReal)
    (h : 0 < (∫ bp in priceSet n b (N-o.1).toNNReal N.toNNReal l o,
      priceInt n b (N-o.1).toNNReal N.toNNReal l o bp) + meetCount n b N.toNNReal N l o) :
    dA n b (N-o.1).toNNReal N.toNNReal l o.2 ≠ ⊥ := by
  have hr : 0 < (N-o.1).toNNReal := Real.toNNReal_pos.mpr (by linarith)
  have hrh : (N-o.1).toNNReal < N.toNNReal :=
    (Real.toNNReal_lt_toNNReal_iff (by linarith)).mpr (by linarith)
  by_cases hp : 0 < ∫ bp in priceSet n b (N-o.1).toNNReal N.toNNReal l o,
      priceInt n b (N-o.1).toNNReal N.toNNReal l o bp
  · obtain ⟨bp,s1,-⟩ := price_nonempty hp
    exact ne_bot_of_gt s1
  · obtain ⟨z₀,-,hA,-⟩ := meeting_cases (show 0 < meetCount n b N.toNNReal N l o by linarith)
    exact meeting_arrival hn hr hrh hq hA

/-- The price cap at one cut. -/
lemma cap_at (hn : good n) (h0 : 0 < o.1) (h1 : o.1 < N)
    (hq : ∀ a, ¬ring n a (N-o.1).toNNReal)
    (h : 0 < (∫ bp in priceSet n b (N-o.1).toNNReal N.toNNReal l o,
      priceInt n b (N-o.1).toNNReal N.toNNReal l o bp) + meetCount n b N.toNNReal N l o) :
    (∫ bp in priceSet n b (N-o.1).toNNReal N.toNNReal l o,
      priceInt n b (N-o.1).toNNReal N.toNNReal l o bp) ≤
        16*(2+stepsVal n b N.toNNReal N l)^2 ∧
      |(o.2:ℝ)| ≤ reachVal n b N.toNNReal N l := by
  have hN : (N.toNNReal:ℝ) = N := Real.coe_toNNReal _ (by linarith)
  have hrh : (N-o.1).toNNReal < N.toNNReal :=
    (Real.toNNReal_lt_toNNReal_iff (by linarith)).mpr (by linarith)
  have h2 := reached hn hrh (weight_arrival hn h0 h1 hq h)
  have h3 := price_le (l := l) (hor := N.toNNReal) hn steps_nonneg (flat_steps hn hrh h2)
  have h4 : 0 ≤ stepsVal n b N.toNNReal N.toNNReal l := steps_nonneg
  rw [hN] at h2 h3 h4
  exact ⟨h3.trans (by nlinarith),h2⟩

/-- E:tt-price-cap for the physical family. -/
theorem price_cap {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N : Ω → Counts}
    {B : Ω → Cell.Bits} {α ζ g : ℝ} {W : ℕ → ℝ} {G : Set Ω} (hG : GoodSet P N B ζ G) :
    (priceFamily N B α W ζ g G).PriceCap P := by
  refine .of_forall fun m l _ => ?_
  filter_upwards [hG.2.1] with ω hω
  have hn := hG.2.2.1 ω hω
  filter_upwards [cut_ae hn α ((m:ℝ)^(1+ζ))] with o ho
  obtain ⟨h0,h1,h2⟩ := ho
  simp only [priceFamily,Sample.weight,ite_eq_left hω]
  intro h
  obtain ⟨h3,h4⟩ := cap_at hn h0 h1 h2 h
  exact ⟨h3,meeting_le,h4.trans (by linarith)⟩

end TetrominoDeposition.Exchange.Weights
