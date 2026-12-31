/-
Le Chen. The bound E:mix-5 from the recursion for the time near a tie.
The constant comes from the constants of the recursion alone, so it is common to all
fractions. Book, Chapter 19, end of the proof of L:mix-space.
-/
module

public import TetrominoDeposition.Mix.PriceCount
public import TetrominoDeposition.Cell.PricedFromRecursion

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace TetrominoDeposition.Mix

open Ages Graphical Cell

universe v

/-- A larger allowance admits more contacts. -/
lemma touchTime_mono {S : Type*} [MeasurableSpace S] (X : Diagram S) (T : ℝ) (m p : ℕ)
    {h h' : ℝ} (hh : h ≤ h') : touchTime X T m p h ≤ touchTime X T m p h' := by
  have hd := div_le_div_of_nonneg_right hh (unit_pos X).le
  unfold touchTime touches
  gcongr with a r
  rename_i ω
  rintro ⟨h₁,h₂⟩
  have e (b : ℝ) : ((b - h'/X.d : ℝ) : WithBot ℝ) ≤ ((b - h/X.d : ℝ) : WithBot ℝ) := by
    exact_mod_cast (by linarith : b - h'/X.d ≤ b - h/X.d)
  exact ⟨(e _).trans h₁,(e _).trans h₂⟩

theorem time_of_recursion (hr : UniformTouchRecursion.{v}) : UniformTouchTime.{v} := by
  obtain ⟨η,hη,hη1,hrec⟩ := hr
  choose A D c H hA hD hc hH hR using hrec (η/8) (by linarith) (by linarith)
  choose C hC hC' using fun p => FixedCount.absorb_power (A := A p) (D := D p) (c := c p)
    (β := 1-η/8) (γ := 1-η) (H₀ := H p) (hA p) (by linarith [hD p]) (hc p) (by linarith)
    (by linarith) (hH p)
  refine ⟨η,C,hη,hη1,fun S _ X T hT m hm p => ?_⟩
  have hT0 : 0 ≤ T := X.pos.le.trans hT
  have hM := one_le_moment X hT m p
  have hd := mesh_le_one X
  refine hC' p (touchTime X T m p) (priceMoment X T m p) hM
    (fun x y _ hxy => touchTime_mono X T m p hxy) ?_ fun x hx => hR p S X T hT m hm x hx
  refine ⟨T * (3 * 2^p * priceMoment X T m p),p+1,by positivity,fun x hx => ?_⟩
  refine (((uniform_price_count S X T hT m hm).2 p).2 x (by linarith)).2.trans
    (ENNReal.ofReal_le_ofReal ?_)
  have g : (1+x)^p ≤ (2*x)^p := pow_le_pow_left₀ (by linarith) (by linarith) p
  have g' : 2*x + X.d ≤ 3*x := by linarith
  calc T * ((2*x + X.d) * (1+x)^p * priceMoment X T m p)
      ≤ T * (3*x * (2*x)^p * priceMoment X T m p) := by gcongr
    _ = T * (3 * 2^p * priceMoment X T m p) * x^(p+1) := by rw [mul_pow, pow_succ]; ring

end TetrominoDeposition.Mix
