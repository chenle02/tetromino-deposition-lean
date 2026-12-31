/-
Le Chen. Failure events for the slab grid and the simultaneous consequences of
avoiding them. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.Contacts.GridRates
public import TetrominoDeposition.Sh.Contacts.GridUnion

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
open Cell.SpatialTest (IsLocal)
open AnchorTest (band)
open GridTests (bag bag_local bag_bound mem_bag)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {N : Ω → Counts} {p om K c h w v b r C : ℝ} {L m : ℕ} {s₀ ℓ : Time} {i : ℤ}

/-- The same grid handles the small dyadic tests and the remaining tail.
The exceptional null set is common to all slab numbers and integer centres. -/
lemma grid_tests (ho : 0 < om) (ho' : om < 1/4) (hp : 16/om < p)
    (hc : 0 < c) (hK : 1 ≤ K) (hL : K+300 ≤ (L:ℝ))
    (hx : GridRates.cutoff p (700*K) L c ≤ h) (hl : h ≤ ℓ) (hu : (ℓ:ℝ) ≤ h^3)
    (hm : h^p ≤ m) (hm' : (m:ℝ) ≤ 2*h^p) (hs : (m:Time)*ℓ ≤ s₀)
    (ht : ∀ q < m, ∀ e : ℤ, SiteTests P N (blockEnd s₀ ℓ (q+1)) ℓ e h w v b r C om K c) :
    let R := h+(m:ℝ)*ℓ
    ∃ E : ℕ → ℕ → Set ClockField,
      (∀ q < m, ∀ j : ℕ,
        IsLocal (strip (band i ((L:ℝ)*max R ((2:ℝ)^j*ℓ)))
          (blockEnd s₀ ℓ (q + L*2^j)) (blockEnd s₀ ℓ q)) (E q j) ∧
        (2^j ≤ m → P {x | fieldOf (N x) full ∈ E q j} ≤
          ENNReal.ofReal (Real.exp (-((m:ℝ)*ℓ)^(1-om) * (((L*2^j:ℕ):ℝ)/m)) / ((m:ℝ)+1))) ∧
        (m ≤ 2^j → P {x | fieldOf (N x) full ∈ E q j} ≤
          ENNReal.ofReal (Real.exp (-(((2:ℝ)^j*ℓ)^(1-om)))))) ∧
      ∀ᵐ x ∂P, ∀ q < m, (∀ j, fieldOf (N x) full ∉ E q j) →
        ∀ e : ℤ, |(e:ℝ)-i| ≤ 300*R → Ready P N x (blockEnd s₀ ℓ (q+1)) ℓ e w v b r C := by
  intro R
  have hh := (GridRates.cutoff_one _ _ _ _).trans hx
  have hp₀ : 0 ≤ p := (show 0 ≤ 16/om by positivity).trans hp.le
  have hm₁ := (Real.one_le_rpow hh hp₀).trans hm
  have hR : 1 ≤ R := hh.trans (le_add_of_nonneg_right (by positivity))
  have hlR : (ℓ:ℝ) ≤ R := (le_mul_of_one_le_left (NNReal.coe_nonneg ℓ) hm₁).trans
    (le_add_of_nonneg_left (zero_le_one.trans hh))
  have hL₁ : 1 ≤ (L:ℝ) := by linarith only [hK,hL]
  have hK₁ : 1 ≤ 700*K := by linarith only [hK]
  unfold SiteTests at ht
  choose! F hb hr using ht
  refine ⟨fun q j => bag i R (fun e => F q e j), ?_, ?_⟩
  · intro q hq j
    refine ⟨bag_local hK hL hs hq (fun e => (hb q hq e j).1), ?_⟩
    have hy : 1 ≤ (2:ℝ)^j := one_le_pow₀ (by norm_num)
    have hprob := bag_bound (F := fun e => F q e j) i hK hR (NNReal.coe_nonneg ℓ)
      hlR hy (fun e => (hb q hq e j).2)
    obtain ⟨small,large⟩ := GridRates.at_cutoff hL₁ ho ho' hp hc hK₁ hx hl hu hm hm' hy
    constructor
    · intro hj
      refine hprob.trans (ENNReal.ofReal_le_ofReal ?_)
      rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, neg_mul]
      exact small (by exact_mod_cast hj)
    · intro hj
      exact hprob.trans (ENNReal.ofReal_le_ofReal (large (by exact_mod_cast hj)))
  · have all := ae_all_iff.mpr fun q : Fin m =>
      ae_all_iff.mpr fun e : ℤ => hr q.val q.isLt e
    filter_upwards [all] with x hx' q hq hn e he
    exact hx' ⟨q,hq⟩ e fun j hf => hn j (mem_bag he hf)

end TetrominoDeposition.Sh.Contacts
