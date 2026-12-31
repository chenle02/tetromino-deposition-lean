/-
Le Chen. Combine the site tests in each slab and at each dyadic level. Book, Chapter
20.
-/
module

public import TetrominoDeposition.Sh.Contacts.PerSite
public import TetrominoDeposition.Sh.Contacts.Time
public import TetrominoDeposition.Sh.Contacts.GreedyLocal

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set
open scoped ENNReal

namespace TetrominoDeposition.Sh.Contacts

open Graphical
open Cell (ClockField fieldOf)
open Cell.BoxRedraw (strip)
open Cell.SpatialTest (IsLocal box)
open AnchorTest (band)

variable {s₀ ℓ : Time} {L m q j : ℕ}

/-- At a possibly saturated bottom the subtraction still describes the window. -/
lemma blockEnd_add (s₀ ℓ : Time) (q r : ℕ) :
    blockEnd s₀ ℓ (q+r) = blockEnd s₀ ℓ q - (r:Time)*ℓ := by
  rw [blockEnd, blockEnd, Nat.cast_add, add_mul, tsub_tsub]

lemma blockEnd_top (hs : (m:Time)*ℓ ≤ s₀) (hq : q < m) :
    blockEnd s₀ ℓ (q+1) + ℓ = blockEnd s₀ ℓ q := by
  rw [blockEnd_add, Nat.cast_one, one_mul, blockEnd]
  refine tsub_add_cancel_of_le (le_tsub_of_add_le_left (le_trans ?_ hs))
  have hq' : (q:Time) + 1 ≤ (m:Time) := by exact_mod_cast (show q+1 ≤ m from hq)
  simpa only [add_mul, one_mul] using mul_le_mul_of_nonneg_right hq' (bot_le : 0 ≤ ℓ)

namespace GridTests

variable {K R h c om y l : ℝ} {i : ℤ} {F : ℤ → Set ClockField}

def bag (i : ℤ) (R : ℝ) (F : ℤ → Set ClockField) : Set ClockField :=
  ⋃ e : ℤ, if |(e:ℝ) - i| ≤ 300*R then F e else ∅

lemma mem_bag {X : ClockField} {e : ℤ} (he : |(e:ℝ) - i| ≤ 300*R) (hx : X ∈ F e) :
    X ∈ bag i R F :=
  mem_iUnion.mpr ⟨e, by rwa [ite_eq_left he]⟩

lemma bag_local (hK : 1 ≤ K) (hL : K+300 ≤ (L:ℝ)) (hs : (m:Time)*ℓ ≤ s₀) (hq : q < m)
    (hf : ∀ e, IsLocal (box (blockEnd s₀ ℓ (q+1)+ℓ)
      (K * ((2:ℝ)^j*ℓ)).toNNReal e (K * ((2:ℝ)^j*ℓ))) (F e)) :
    IsLocal (strip (band i ((L:ℝ) * max R ((2:ℝ)^j*ℓ)))
      (blockEnd s₀ ℓ (q + L*2^j)) (blockEnd s₀ ℓ q)) (bag i R F) := by
  apply IsLocal.iUnion
  intro e
  split
  · rename_i he
    have hl : (K * ((2:ℝ)^j*ℓ)).toNNReal ≤ ((L*2^j:ℕ):Time)*ℓ := by
      apply Real.toNNReal_le_iff_le_coe.mpr
      rw [NNReal.coe_mul, NNReal.coe_natCast, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
        mul_assoc]
      exact mul_le_mul_of_nonneg_right (by linarith only [hL]) (by positivity)
    have hr : |(e:ℝ) - i| + K * ((2:ℝ)^j*ℓ) ≤ (L:ℝ) * max R ((2:ℝ)^j*ℓ) := by
      have ht := le_max_right R ((2:ℝ)^j*ℓ)
      have hn := le_trans (by positivity : 0 ≤ (2:ℝ)^j*ℓ) ht
      calc
        _ ≤ 300 * max R ((2:ℝ)^j*ℓ) + K * max R ((2:ℝ)^j*ℓ) :=
          add_le_add (he.trans (mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num)))
            (mul_le_mul_of_nonneg_left ht (zero_le_one.trans hK))
        _ ≤ _ := by
          rw [← add_mul, add_comm (300:ℝ)]
          exact mul_le_mul_of_nonneg_right hL hn
    have hg := hf e
    rw [blockEnd_top hs hq] at hg
    rw [blockEnd_add]
    exact hg.mono (Cell.SpatialTest.box_mono hl hr)
  · exact Cell.SpatialTest.isLocal_empty _

lemma bag_price (hK : 1 ≤ K) (hR : 1 ≤ R) (hl : 0 ≤ l) (hlR : l ≤ R) (hy : 1 ≤ y) :
    (2 * (300*R) + 1) * price K c h om (y*l) y ≤ price (700*K) c h om (R*y) y := by
  have hry := le_mul_of_one_le_right (zero_le_one.trans hR) hy
  have hbase : 1 ≤ 1 + R*y := by linarith only [hR,hry]
  have hb := zero_lt_one.trans_le hbase
  have hdom : (1 + y*l)^K ≤ (1 + R*y)^K := by
    have hmul := mul_le_mul_of_nonneg_right hlR (zero_le_one.trans hy)
    rw [mul_comm l] at hmul
    exact Real.rpow_le_rpow (by positivity) (add_le_add le_rfl hmul) (zero_le_one.trans hK)
  unfold price
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
  calc
    _ ≤ (700*(1+R*y)) * (K*(1+R*y)^K) :=
      mul_le_mul (by linarith only [hR,hry])
        (mul_le_mul_of_nonneg_left hdom (zero_le_one.trans hK)) (by positivity) (by positivity)
    _ = 700*K*(1+R*y)^(K+1) := by rw [Real.rpow_add_one hb.ne']; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hbase (by linarith only [hK])) (by positivity)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N : Ω → Counts}

lemma bag_bound (i : ℤ) (hK : 1 ≤ K) (hR : 1 ≤ R) (hl : 0 ≤ l) (hlR : l ≤ R)
    (hy : 1 ≤ y)
    (hf : ∀ e, P {x | fieldOf (N x) full ∈ F e} ≤ ENNReal.ofReal (price K c h om (y*l) y)) :
    P {x | fieldOf (N x) full ∈ bag i R F} ≤ ENNReal.ofReal (price (700*K) c h om (R*y) y) := by
  let W := fun e : ℤ =>
    {x | fieldOf (N x) full ∈ (if |(e:ℝ) - i| ≤ 300*R then F e else ∅)}
  have hu : {x | fieldOf (N x) full ∈ bag i R F} = ⋃ e, W e := by
    ext x
    simp only [bag,W,mem_ofPred_eq,mem_iUnion]
  rw [hu]
  apply (measure_iUnion_le W).trans
  refine le_trans (price_sum_le (i:ℝ) (h := 300*R) (by positivity) _
    (ENNReal.ofReal (price K c h om (y*l) y)) ?_ ?_) ?_
  · intro e he
    by_contra he'
    exact he (by simp [W, he'])
  · intro e
    by_cases he : |(e:ℝ) - i| ≤ 300*R
    · simpa only [W, ite_eq_left he] using hf e
    · simp [W, he]
  · rw [← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (bag_price hK hR hl hlR hy)

end GridTests

end TetrominoDeposition.Sh.Contacts
