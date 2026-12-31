/- Le Chen. The compact test catches the actual forward or reverse objective
as soon as one maximizer is inside and both approximation errors are small. -/
module

public import TetrominoDeposition.Goe.GeoBrownian.Grid

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open Set
namespace TetrominoDeposition.Goe.Geo.Tilt

variable {m : ℕ} {R h ε : ℝ} {w : Weights} {I : Patch R} {rev : Bool} {x : ℤ} {s : Sample}

lemma base_price (hn : 0 < scale m) (hr : 3*(ray (levels h m):ℝ) = levels h m)
    (hi : SliceNear h R (ε/2) m w I)
    (he : Errors (scale m) (levels h m) rev w x (ε/2))
    (hx : pos (scale m) x ∈ Icc (-R) R)
    {k : ℤ} (hk : pos (scale m) k ∈ Icc (-R) R) (hkw : k ∈ window (levels h m) rev x) :
    |price rev I (curve (scale m) s) ⟨_,hx⟩ ⟨_,hk⟩ -
      offer (scale m) (levels h m) rev w (scaledH (scale m) s) x k| ≤ ε := by
  have e (j : ℤ) (hj : pos (scale m) j ∈ Icc (-R) R) (i : ℤ)
      (hit : pos (scale m) i ∈ Icc (-R) R) :
      |scaled (scale m) w (levels h m) i (j + ray (levels h m)) - I (⟨_,hit⟩,⟨_,hj⟩)| ≤ ε/2 := by
    have t := hi i (j + ray (levels h m)) hit ((aligned hr _ j).symm ▸ hj)
    simpa only [aligned hr,pos] using t
  have g := abs_le.mp (he k hkw)
  have d := curve_site hn s k
  change curve (scale m) s (pos (scale m) k) = _ at d
  unfold price offer
  cases rev
  · simp only [Bool.false_eq_true,↓reduceIte,d,add_sub_add_left_eq_sub,base] at g ⊢
    exact abs_le.mpr (by constructor <;> linarith [abs_le.mp (e x hx k hk)])
  · simp only [↓reduceIte,d,add_sub_add_left_eq_sub,base] at g ⊢
    exact abs_le.mpr (by constructor <;> linarith [abs_le.mp (e k hk x hx)])

lemma test_of (hn : 0 < scale m) (hr : 3*(ray (levels h m):ℝ) = levels h m)
    (hR : 6 * R * width (scale m) ≤ levels h m)
    (hi : SliceNear h R (ε/2) m w I)
    (he : Errors (scale m) (levels h m) rev w x (ε/2))
    (hx : |pos (scale m) x| ≤ R)
    (hp : ∃ k ∈ window (levels h m) rev x,
      offer (scale m) (levels h m) rev w (scaledH (scale m) s) x k =
      best (scale m) (levels h m) rev w (scaledH (scale m) s) x ∧ |pos (scale m) k| ≤ R) :
    Test rev R ε (scale m) x I (curve (scale m) s)
      (best (scale m) (levels h m) rev w (scaledH (scale m) s) x) := by
  refine ⟨abs_le.mp hx,?_,?_⟩
  · intro k hk
    have hw := window_all hn hr hR rev hx (abs_le.mpr hk)
    refine le_trans ?_ ((best_spec _ _ _ _ _ _).2 ⟨k,hw,rfl⟩)
    exact sub_le_comm.mp (abs_le.mp (base_price (s := s) hn hr hi he (abs_le.mp hx) hk hw)).2
  · obtain ⟨k,hw,e,hk⟩ := hp
    refine ⟨k,abs_le.mp hk,?_⟩
    have t := (abs_le.mp (base_price (s := s) hn hr hi he (abs_le.mp hx) (abs_le.mp hk) hw)).1
    linarith

end TetrominoDeposition.Goe.Geo.Tilt
