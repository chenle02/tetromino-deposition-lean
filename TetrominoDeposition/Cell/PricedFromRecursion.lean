/-
Le Chen. The weighted contact time from its recursion. Book, Chapter 15.
-/
module

public import TetrominoDeposition.Cell.ContactRecursionTarget
public import TetrominoDeposition.Cell.PricedAbsorb

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace TetrominoDeposition.Cell

open Graphical IncrementSupply FlatIncrements

universe u

/-- A larger allowance admits more contacts. -/
lemma contactTime_mono {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (N : Ω → Counts)
    (M : Ω → Bits) (t : Time) (y : ℤ) (p : ℕ) {h h' : ℝ} (hh : h ≤ h') :
    contactTime P N M t y p h ≤ contactTime P N M t y p h' := by
  unfold contactTime
  gcongr with a s
  rename_i ω
  rintro ⟨h₁,h₂⟩
  have e : ((best (N ω) (marks (M ω)) t y a - h' : ℝ) : WithBot ℝ) ≤
      ((best (N ω) (marks (M ω)) t y a - h : ℝ) : WithBot ℝ) := by
    exact_mod_cast (by linarith : best (N ω) (marks (M ω)) t y a - h' ≤
      best (N ω) (marks (M ω)) t y a - h)
  exact ⟨e.trans h₁,e.trans h₂⟩

theorem pricedFromRecursion : PricedFromRecursion.{u} := by
  intro α _ hcount ⟨η,hη,hη1,hrec⟩
  choose A D c H hA hD hc hH hR using hrec (η/8) (by linarith) (by linarith)
  choose C hC hC' using fun p => FixedCount.absorb_power (A := A p) (D := D p) (c := c p)
    (β := 1-η/8) (γ := 1-η) (H₀ := H p) (hA p) (by linarith [hD p]) (hc p) (by linarith)
    (by linarith) (hH p)
  refine ⟨η,C,hη,hη1,fun Ω _ P _ N M hcl t ht n hn p => ?_⟩
  obtain ⟨-,hp⟩ := hcount α Ω P N M hcl t ht n hn
  obtain ⟨hT,-,hw⟩ := hp p
  refine hC' p (contactTime P N M t n p) (scale P N M t n p) hT
    (fun x y _ hxy => contactTime_mono P N M t n p hxy) ?_ fun x hx => ?_
  · refine ⟨t * (3 * 2^p * scale P N M t n p),p+1,by positivity,fun x hx => ?_⟩
    refine (hw x hx).2.1.trans (ENNReal.ofReal_le_ofReal ?_)
    have g : (1+x)^p ≤ (2*x)^p := pow_le_pow_left₀ (by linarith) (by linarith) p
    calc (t:ℝ) * (3*x * (1+x)^p * scale P N M t n p)
        ≤ t * (3*x * (2*x)^p * scale P N M t n p) := by gcongr
      _ = t * (3 * 2^p * scale P N M t n p) * x^(p+1) := by rw [mul_pow, pow_succ]; ring
  · exact hR p Ω P N M hcl t ht n hn x hx

end TetrominoDeposition.Cell
