/-
Le Chen. T:sh-order, I4a, following SQ1 Q4. Ratio improvement in nonnegative real time,
Chapter 20. The deterministic argument uses a subadditive shortfall and a joining inequality.
Adapted from Sh/Scales/HeightSaving.lean for the upright bar (move reward 3/4).
-/
module

public import TetrominoDeposition.Sh.UprightScales.Packing
public import TetrominoDeposition.Sh.UprightScales.Ratios
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Set
open scoped NNReal

namespace TetrominoDeposition.Sh.UprightScales

open Graphical

namespace Scalar

open Ages.Diagram

variable {F H f V : ℝ → ℝ} {D R K t s m l : ℝ}

lemma shortfall_bound {N : ℝ → ℝ} (hk : 0 < K)
    (hH : ∀ x, 1 ≤ x → 1 ≤ H x)
    (hs : ∀ x y, 0 ≤ x → 0 ≤ y → N (x+y) ≤ N x + N y)
    (hb : ∀ t : ℝ, 1 ≤ t → ∀ r ∈ Icc (0 : ℝ) t, N r ≤ K*H t)
    (t : ℝ) (ht : 1 ≤ t) (x : ℝ) (hx : 0 ≤ x) :
    N x ≤ K*(1+x/t)*H t := by
  have ht' := zero_lt_one.trans_le ht
  have hh := zero_lt_one.trans_le (hH t ht)
  obtain ⟨n,r,hr,hr',he,hn⟩ := ratio_remainder ht' hx
  calc
    _ = N (n*t+r) := congrArg N he
    _ ≤ n * N t + N r := ratio_plateau_subadd hs ht'.le hr n
    _ ≤ n * (K*H t) + K*H t :=
        add_le_add (mul_le_mul_of_nonneg_left (hb t ht t ⟨ht'.le,le_rfl⟩)
          (Nat.cast_nonneg _)) (hb t ht r ⟨hr,hr'⟩)
    _ ≤ x/t * (K*H t) + K*H t := by
        exact add_le_add_left (mul_le_mul_of_nonneg_right hn (mul_pos hk hh).le) _
    _ = _ := by ring

lemma height_saving {g : ℝ → ℝ} {L B h : Time → ℝ} {cap : ℝ} {N : ℝ → ℝ}
    (he : Upright.Scale.Envelope g L B h cap) (hK : 1 ≤ K)
    (hL : ∀ t, 0 ≤ L t)
    (hshort : ∀ t : ℝ, 1 ≤ t → ∀ p ∈ Icc (0 : ℝ) t, N p ≤ K*B t.toNNReal)
    (hvar : ∀ t : ℝ, 1 ≤ t → ∀ p ∈ Icc (0 : ℝ) t, V p ≤ (K*B t.toNNReal)^2)
    (hNs : ∀ p r, 0 ≤ p → 0 ≤ r → N (p+r) ≤ N p + N r)
    (hfs : ∀ p r, 0 ≤ p → 0 ≤ r → f (p+r) ≤ f p + f r)
    (hdom : ∀ p : ℝ, 0 ≤ p → 0 ≤ f p ∧ f p ≤ N p ∧ L p.toNNReal ≤ 2*N p)
    (hjoin : ∀ p r : ℝ, 0 ≤ p → 0 ≤ r → ∀ n : ℕ,
      L (n*p+r).toNNReal ≤ 2*Real.sqrt (n*V p+V r) + 2*(n*f p+f r - f (n*p+r))) :
    ∃ ζ : ℝ, 0 < ζ ∧ ∀ t T : Time, 1 ≤ t → t ≤ T →
      B T / B t ≤ 2*(1+4*K)*((T:ℝ)/t)^(1-ζ) := by
  let H := fun t : ℝ => B t.toNNReal
  let F := fun t : ℝ => L t.toNNReal
  have hh (t : ℝ) (ht : 1 ≤ t) : 1 ≤ H t :=
    (he t.toNNReal (by simpa only [Real.toNNReal_one] using Real.toNNReal_mono ht)).1
  have hn := shortfall_bound (zero_lt_one.trans_le hK) hh hNs hshort
  have hu (t : ℝ) (ht : 1 ≤ t) (p : ℝ) (hp : 0 ≤ p) : F p ≤ 2*K*(1+p/t)*H t := by
    exact (hdom p hp).2.2.trans ((mul_le_mul_of_nonneg_left (hn t ht p hp) zero_le_two).trans_eq
      (by ring))
  obtain ⟨ζ,hζ,hz⟩ := saved_power hK (fun _ ht => real_lub he ht) hh (fun _ _ => hL _) hu
    (fun x hx => (hdom x hx).1) hfs
    (fun t ht p hp => (hdom p hp).2.1.trans (hn t ht p hp)) hvar hjoin
  refine ⟨ζ,hζ,?_⟩
  intro t T ht htT
  simpa only [H, Real.toNNReal_coe] using
    hz t T (by exact_mod_cast ht) (by exact_mod_cast htT)

end Scalar

end TetrominoDeposition.Sh.UprightScales
