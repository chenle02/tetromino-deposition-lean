/-
Le Chen. Choose the square return slab at allowance h. Book, Chapter 20
(E:sh-contacts-7).
-/
module

public import TetrominoDeposition.Sh.AnchorTestsTarget
public import TetrominoDeposition.Cell.SlabLengths

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set
open scoped ENNReal

namespace TetrominoDeposition.Sh.Contacts

open Graphical Cell.SpatialTest
open AnchorTest (returns fast twoFast)

universe u

variable {I : ℝ → ℝ}

/-- Save half a power of h even after paying for the width and a fixed
constant K. The exponent e may be any of the prescribed slab powers. -/
private lemma width_reserve {D D₃ K C b h : ℝ} {w ℓ : ℕ}
    (hD₃ : 0 < D₃) (hK : 1 ≤ K) (hC : 1 ≤ C) (hb : 0 < b) (hb1 : b ≤ 1)
    (hh : 0 < h) (hl : h ≤ (ℓ : ℝ))
    (hs : K*(C+1) * b^(-(D₃ + max D 0)) ≤ h^(1/2 : ℝ))
    (hw : (w : ℝ) ≤ C * b^(-D₃)) :
    (w : ℝ)+1 ≤ h^(1/2 : ℝ) ∧
    ∀ e ≤ D, K*((w : ℝ)+1) * h^(1/2 : ℝ) ≤ b^e * ℓ := by
  have hbD : 1 ≤ b^(-D₃) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hb hb1 (neg_nonpos.mpr hD₃.le)
  have hw' : (w : ℝ)+1 ≤ (C+1)*b^(-D₃) := by
    rw [add_mul, one_mul]
    exact add_le_add hw hbD
  have hK₀ := zero_le_one.trans hK
  have hC₀ := zero_le_one.trans hC
  have bound (e : ℝ) (he : e ≤ max D 0) :
      K*((w : ℝ)+1) ≤ b^e * h^(1/2 : ℝ) := by
    calc
      _ ≤ K*((C+1)*b^(-D₃)) := mul_le_mul_of_nonneg_left hw' hK₀
      _ = K*(C+1)*b^(-D₃) := (mul_assoc _ _ _).symm
      _ ≤ K*(C+1)*b^(e + -(D₃ + max D 0)) :=
        mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_ge hb hb1 (by linarith only [he])) (by positivity)
      _ = b^e * (K*(C+1)*b^(-(D₃ + max D 0))) := by rw [Real.rpow_add hb]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hs (Real.rpow_nonneg hb.le _)
  have h0 := bound 0 (le_max_right _ _)
  rw [Real.rpow_zero, one_mul] at h0
  refine ⟨(le_mul_of_one_le_left (by positivity) hK).trans h0, fun e he => ?_⟩
  calc
    _ ≤ b^e * h^(1/2 : ℝ) * h^(1/2 : ℝ) :=
      mul_le_mul_of_nonneg_right (bound e (he.trans (le_max_left _ _))) (by positivity)
    _ = b^e * h := by
      rw [mul_assoc, ← Real.rpow_add hh, show (1/2 : ℝ) + 1/2 = 1 by norm_num, Real.rpow_one]
    _ ≤ _ := mul_le_mul_of_nonneg_left hl (Real.rpow_nonneg hb.le _)

/-- The lower side of E:sh-contacts-7 follows for the same b and ℓ. -/
lemma lengths_rate_lower {σ c C ρ η L C' h b : ℝ} {w ℓ : ℕ}
    (hp : Cell.Rate.PowerBounds I σ c C) (hc : 0 ≤ c) (hL : 1 ≤ L) (hh : 1 ≤ h)
    (hl : Cell.Slab.Lengths I ρ η L C' h b w ℓ) : c*h*b ≤ ℓ * I b := by
  obtain ⟨hb,hb2,_,_,_,_,hlo,_⟩ := hl
  have hhb := (le_mul_of_one_le_left (zero_le_one.trans hh) hL).trans hlo
  calc
    _ ≤ c*(b*ℓ)*b := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hhb hc) hb.le
    _ = (ℓ : ℝ) * (c*b^2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (hp b hb (by linarith only [hb2])).1 (by positivity)

/-- Choose η before L and K. The slab length is a positive multiple of
the unit from Q6. For each origin and centre the event F is common to
all clock spaces. No exceptional event or fast-path threshold is changed. -/
lemma anchor_lengths (hI : AnchorRate.{u} I) (hr : AnchorReturn.{u} I)
    {ρ : ℝ} (hρ : 0 < ρ) (D : ℝ) :
    ∃ η : ℝ, 0 < η ∧ η < 1 ∧ ∀ L K : ℝ, 1 ≤ L → 1 ≤ K → ∃ C H : ℝ, 1 ≤ C ∧ 1 ≤ H ∧
    ∀ h : ℝ, H ≤ h → ∃ (b : ℝ) (w ℓ : ℕ),
      Cell.Slab.Lengths I ρ η L C h b w ℓ ∧ I (2*b) ≤ 8 * I b ∧
      (w : ℝ)+1 ≤ h^(1/2 : ℝ) ∧
      (∀ e ≤ D, K*((w : ℝ)+1) * h^(1/2 : ℝ) ≤ b^e * ℓ) ∧
      ∀ (s : Time) (i : ℤ),
        let l : Time := (ℓ : Time)
        ∃ F : Set Cell.ClockField, IsLocal (box (s+l) l i w) F ∧
          ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
            (N : Ω → Counts), Clocks P N →
            let v := anchorSpeed P N 0
            Real.exp (-(1.1 * (l : ℝ) * I b)) ≤ P.real {z | Cell.fieldOf (N z) full ∈ F} ∧
            (∀ᵐ z ∂P, Cell.fieldOf (N z) full ∈ F → returns (N z) s l i w ((v+b) * l)) ∧
            P.real {z | twoFast (N z) v s l i w (0.995 * b * l)} ≤
              Real.exp (-(1.75 * (l : ℝ) * I b)) ∧
            P.real {z | ∃ p, fast (N z) v s l i w (3 * b * l) p} ≤
              Real.exp (-(1.75 * (l : ℝ) * I b)) := by
  obtain ⟨_,_,_,_,⟨σ,c,CI,hσ,hσ1,hc,hCI,hpow⟩,hdbl⟩ := hI
  obtain ⟨D₃,C₃,hD₃,hC₃,hret⟩ := hr
  have hD := add_pos_of_pos_of_nonneg hD₃ (le_max_right D 0)
  obtain ⟨η,hη,hη1,hlen⟩ := Cell.Slab.lengths_exist hσ hσ1 hc hCI hpow hdbl hD hρ
  refine ⟨η,hη,hη1, fun L K hL hK => ?_⟩
  have hbig : C₃+1 ≤ K*(C₃+1) := le_mul_of_one_le_left (by linarith only [hC₃]) hK
  obtain ⟨C,H,hC,hH,chooseB⟩ := hlen L (K*(C₃+1)) hL (by linarith only [hC₃,hbig])
  refine ⟨C,H,hC,hH, fun h hh => ?_⟩
  obtain ⟨b,hb,hb2,hdb,hs,chooseM⟩ := chooseB h hh
  obtain ⟨w,l₀,hw,hl₀,hw',hl₀',ret⟩ := hret b hb hb2 hdb
  have hb1 : b ≤ 1 := by linarith only [hb2]
  have hwide : C₃*b^(-D₃) ≤ K*(C₃+1)*b^(-(D₃ + max D 0)) :=
    mul_le_mul (by linarith only [hbig])
      (Real.rpow_le_rpow_of_exponent_ge hb hb1 (by linarith only [le_max_right D 0]))
      (Real.rpow_nonneg hb.le _) (by linarith only [hC₃,hbig])
  obtain ⟨m,_,hl⟩ := chooseM w l₀ hw hl₀ (hw'.trans hwide) (hl₀'.trans hwide)
  have hh1 := hH.trans hh
  have hlen' : h ≤ ((m*l₀ : ℕ) : ℝ) := by
    have blo := hl.2.2.2.2.2.2.1
    exact ((le_mul_of_one_le_left (zero_le_one.trans hh1) hL).trans blo).trans
      (mul_le_of_le_one_left (by positivity) hb1)
  have hgoal := (hwide.trans hs).trans
    ((Real.rpow_le_self_of_one_le hh1 (show (1/2 : ℝ) ≤ 1 by norm_num)).trans hlen')
  obtain ⟨hwid,hroom⟩ := width_reserve hD₃ hK hC₃ hb hb1 (zero_lt_one.trans_le hh1)
    hlen' hs hw'
  exact ⟨b,w,m*l₀,hl,hdb,hwid,hroom,ret m hgoal⟩

end TetrominoDeposition.Sh.Contacts
