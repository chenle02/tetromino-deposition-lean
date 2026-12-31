/- Le Chen. I6. Adapted from Sh/Lower/PaymentLimit. Book, Chapter 20. -/
module

public import TetrominoDeposition.Sh.UprightLower.Earn
public import TetrominoDeposition.Sh.UprightLower.TurnBoxes
public import TetrominoDeposition.Cell.IncrementPricesEarly
public import TetrominoDeposition.Cell.PaymentLimit

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Filter
open scoped Topology

namespace TetrominoDeposition.Sh.Upright.Ties

open Graphical
open Cell.Competition (boxRows fill_count fill_mark payment_limit)
open Cell.IncrementPrices (pairRate)

universe u

/-- Use the actual gain of the enlarged word. Every meeting on a tie
eventually turns in all sufficiently large boxes. -/
lemma pay_short (hd : MoveDuality) (hg : MoveGain) (hh : Growth.BarHinge.{u})
    {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N : Ω → Counts} (h : Clocks P N) {n : ℕ} (hy : 1 ≤ n) {t Δ : Time} (hΔ : Δ ≤ t/2)
    (a : ℤ) {M : ℝ}
    (hM : ∀ᶠ q : ℕ in atTop,
      P.real {ω | boxRows N (fun _ => full) q ω ∈ shortSet q n a Δ (t/2) t} ≤ M) :
    (3/4) * pairRate 1 Δ * (P.real {ω | Meet N t n ω ∧ diff N t n ω = (price a)} - M) ≤
      gain P N t n a := by
  have h₀ : 0 ≤ (3/4) * pairRate 1 Δ := by
    unfold pairRate
    rw [show ((1:unitInterval):ℝ) = 1 from rfl]
    positivity
  have hl : Tendsto (fun q => ∫ ω, MoveSearch.boxGain (3/4) n 0 (price a) t q (N ω) full ∂P)
      atTop (𝓝 (gain P N t n a)) :=
    ((hh Ω P N h t 0).2.1 (price a) n hy).2
  let S := fun q => P.real {ω | boxRows N (fun _ => full) q ω ∈ shortSet q n a Δ (t/2) t}
  have hm : Tendsto (fun q => (3/4) * pairRate 1 Δ * max (S q) M) atTop (𝓝 ((3/4) * pairRate 1 Δ * M)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hM] with q hq
    rw [max_eq_right hq]
  have key := payment_limit (P:=P)
    (E:=fun q => {ω | boxRows N (fun _ => full) q ω ∈ turnSet q n a (t/2) t})
    h₀ (hl.add hm) (A:={ω | Meet N t n ω ∧ diff N t n ω = (price a)}) ?_ fun q => ?_
  · rw [mul_sub]; linarith
  · filter_upwards [(depth_and_good h).2] with ω hω hF
    filter_upwards [turn_in_boxes (N:=N) (ω:=ω) hd hω hy hF.1 hF.2] with q hq
    obtain ⟨p,hp⟩ := hq
    exact ⟨p,(hp.congr (fun i hi => (fill_count hi).symm) fun k hk => (fill_mark hk).symm).1⟩
  · have g := pay_box (t:=t) hd hg hh h hy hΔ a q
    have g' : P.real {ω | boxRows N (fun _ => full) q ω ∈ turnSet q n a (t/2) t} ≤
        P.real {ω | boxRows N (fun _ => full) q ω ∈ waitSet q n a Δ (t/2) t} + S q := by
      refine (measureReal_mono fun ω hω => ?_).trans (measureReal_union_le _ _)
      by_cases hs : boxRows N (fun _ => full) q ω ∈ shortSet q n a Δ (t/2) t
      · exact Or.inr hs
      · exact Or.inl ⟨hω,hs⟩
    calc
      _ ≤ (3/4) * pairRate 1 Δ *
          (P.real {ω | boxRows N (fun _ => full) q ω ∈ waitSet q n a Δ (t/2) t} + S q) :=
        mul_le_mul_of_nonneg_left g' h₀
      _ = (3/4) * pairRate 1 Δ * P.real
          {ω | boxRows N (fun _ => full) q ω ∈ waitSet q n a Δ (t/2) t} + (3/4) * pairRate 1 Δ * S q :=
        mul_add _ _ _
      _ ≤ _ := add_le_add g (mul_le_mul_of_nonneg_left (le_max_left _ _) h₀)

end TetrominoDeposition.Sh.Upright.Ties
