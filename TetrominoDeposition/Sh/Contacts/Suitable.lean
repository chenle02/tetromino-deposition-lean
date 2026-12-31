/-
Le Chen. T:sh-order. Local suitability for the successful return in a single
slab. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.Contacts.WinSet
public import TetrominoDeposition.Sh.Contacts.SuccessRates
public import TetrominoDeposition.Cell.SlabFresh

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set
open scoped ENNReal

namespace TetrominoDeposition.Sh.Contacts

open Graphical

open AnchorTest (returns fast twoFast band)
open Cell (ClockField fieldOf)
open Cell.SpatialTest (IsLocal box)
open Cell.BoxRedraw (redraw)
open Cell.Slab (Lengths box_strip fresh_bound)

universe u
variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {s : Time} {i : ℤ} {w ℓ : ℕ} {b v : ℝ}

/-- A positive test on the band has conditional probability at least
exp(−1.2 ℓ I) after deleting a bad event whose conditional probability
is below exp(−1.3 ℓ I). Suitability is local on the *old* slab. -/
lemma suitable (hc : MarkedClocks 1 P N (fun _ => full)) {I : ℝ → ℝ}
    {ρ lam A C h : ℝ} (hl : Lengths I ρ lam A C h b w ℓ)
    (hA : 1 ≤ A) (hC : 0 ≤ C) (hlam : 0 < lam) (hh : SuccessRates.threshold C lam ≤ h)
    (hv : ∀ (Ω' : Type u) [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P']
      (N' : Ω' → Counts), Clocks P' N' → anchorSpeed P' N' 0 = v)
    {F : Set ClockField} (loc : IsLocal (box (s+ℓ) ℓ i w) F)
    (hF : ∀ (Ω' : Type u) [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P']
      (N' : Ω' → Counts), Clocks P' N' →
      let v' := anchorSpeed P' N' 0
      Real.exp (-(1.1 * ℓ * I b)) ≤ P'.real {x | fieldOf (N' x) full ∈ F} ∧
      (∀ᵐ x ∂P', fieldOf (N' x) full ∈ F → returns (N' x) s ℓ i w ((v'+b) * ℓ)) ∧
      P'.real {x | twoFast (N' x) v' s ℓ i w (0.995 * b * ℓ)} ≤ Real.exp (-(1.75 * ℓ * I b)) ∧
      P'.real {x | ∃ p, fast (N' x) v' s ℓ i w (3 * b * ℓ) p} ≤ Real.exp (-(1.75 * ℓ * I b))) :
    ∃ U V : Set ClockField,
      IsLocal (box (s+ℓ) ℓ i ((w : ℝ) + 4 * (73 * (ℓ : ℝ)))) U ∧
      P {x | fieldOf (N x) full ∈ U} ≤ ENNReal.ofReal (Real.exp (-(1/4 * ℓ * I b))) ∧
      (∀ᵐ x ∂P, fieldOf (N x) full ∉ U → ENNReal.ofReal (Real.exp (-(1.2 * ℓ * I b))) ≤
        P {y | redraw (band i w) s (s+ℓ) (fieldOf (N x) full) (fieldOf (N y) full) ∈ F \ V}) ∧
      ∀ (n : Counts) (M : Cell.Bits), good n → (∀ j, ¬ ring n j s) → fieldOf n M ∈ F \ V →
        returns n s ℓ i w ((v+b) * ℓ) ∧
        (¬ twoFast n v s ℓ i w (0.995 * b * ℓ)) ∧
        ¬ ∃ p, fast n v s ℓ i w (3 * b * ℓ) p := by
  have hℓ : 0 < (ℓ : Time) := by
    have h₁ : 1 ≤ ℓ := hl.2.2.2.2.2.1
    exact_mod_cast (show 0 < ℓ from h₁)
  let e := Real.exp (-(1.75 * ℓ * I b))
  have he : 0 < e := Real.exp_pos _
  obtain ⟨V,hV,hP,hwin⟩ := win_set hc hℓ (v := v) (b := b) (e := ENNReal.ofReal e)
    (k := 73 * ℓ) (by simp) loc (by
      intro Ω' _ P' _ N' h'
      have r := hF Ω' P' N' h'
      dsimp only at r
      rw [hv Ω' P' N' h'] at r
      refine ⟨r.2.1,?_,?_⟩
      · exact (ofReal_measureReal (measure_ne_top _ _)).symm.trans_le
          (ENNReal.ofReal_le_ofReal r.2.2.1)
      · exact (ofReal_measureReal (measure_ne_top _ _)).symm.trans_le
          (ENNReal.ofReal_le_ofReal r.2.2.2))
  obtain ⟨hg,hbad⟩ := SuccessRates.of_lengths hl hA hC hlam hh
  have hpos := ENNReal.ofReal_le_of_le_toReal (hg.trans (hF Ω P N hc.1).1)
  have hsmall : P {x | fieldOf (N x) full ∈ V} ≤
      ENNReal.ofReal (2 * e + (2 * (w : ℝ) + 1) * Real.exp (-(ℓ : ℝ))) := by
    refine hP.trans (le_of_eq ?_)
    rw [← ENNReal.ofReal_add he.le he.le,← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul
      (Nat.cast_nonneg _),← ENNReal.ofReal_add (by positivity) (by positivity)]
    push_cast
    rw [two_mul e]
  simp only [box_strip] at hV loc ⊢
  obtain ⟨U,hU,hprob,hgood⟩ := fresh_bound hc (show s ≤ s+(ℓ : Time) from le_self_add)
    loc hV (Real.exp_pos _).le (Real.exp_pos _) hpos hsmall
  refine ⟨U,V,by simpa only [Nat.cast_mul,Nat.cast_ofNat] using hU,
    hprob.trans (ENNReal.ofReal_le_ofReal ?_),hgood,hwin⟩
  rw [div_eq_mul_inv,← Real.exp_neg,neg_neg]
  exact hbad

end TetrominoDeposition.Sh.Contacts
