/-
Le Chen. T:sh-order. C2 of P:sh-contacts. Book, Chapter 20. At zero slope the gain at
each integer price is nonnegative by the monotonicity of the tilted hinge. The price identity
and the paid meetings give the increment and both variance bounds.
-/
module

public import TetrominoDeposition.Sh.Lower.IdentitySum
public import TetrominoDeposition.Sh.Lower.Payment
public import TetrominoDeposition.Sh.Lower.VarianceLower
public import TetrominoDeposition.Sh.Lower.MeetingHalf
public import TetrominoDeposition.Sh.Lower.Bond

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TetrominoDeposition.Sh

open Lower

universe u

theorem anchorLower_of (hd : MoveDuality) (hg : MoveGain) (hh : AnchorHinge.{u})
    (hj : AnchorContacts.{u}) (hL : AnchorSpatial.{u}) (hR : AnchorRedraw.{u}) :
    AnchorLower.{u} := by
  have hid : AnchorPriceIdentity.{u} := by
    apply priceIdentity_of
    intro Ω _ P _ N hN t _ n _ a
    exact sub_nonneg.mpr ((hh Ω P N hN t 0).2.2.1 (a : ℝ) (Nat.le_succ n))
  have hp := paid_prices hd hg hh hj hL hR hid
  obtain ⟨a,ha,hm⟩ := meeting_half.{u}
  obtain ⟨K,hK⟩ := bond hL
  refine ⟨hid,hp,variance_lower hid hp (K := K) (T := 2) ha le_rfl ?_⟩
  intro Ω _ P _ N hN t ht
  have hF := score_memLp hN t 0
  exact ⟨hF,(score_memLp hN t (-1)).sub hF,hK Ω P N hN t,
    fun n hn => ⟨abs_integral_le hN t n,hm Ω P N hN t ht n hn⟩⟩

end TetrominoDeposition.Sh
