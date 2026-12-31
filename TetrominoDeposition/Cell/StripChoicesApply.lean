/-
Le Chen. Supply all hypotheses of the single division estimate. Book, Chapter 14
L:power-median.
-/
module

public import TetrominoDeposition.Cell.StripChoicesPieces

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter

namespace TetrominoDeposition.Cell

open Chord Graphical

namespace StripChoices

lemma apply_division {H : ℕ} {α : unitInterval} {ρ : Measure Film} [IsProbabilityMeasure ρ]
    {T : Time} {v : ℝ → ℝ} {a u : ℝ} {b : Bool} {m z π D C₀ C : ℝ} {S W : Time → ℝ}
    (hc : MarkedClocks α ρ frames flags)
    (hH : 2040000 ≤ (H:ℝ)) (hπ : 0 < π)
    (hu : DivisionAt D C₀ C H)
    (hy : RampScales T (periodRatio H) S)
    (hr : Ranges ρ T v a u C₀ (base H) (periodRatio H) π S W)
    (hw : Witness α ρ T u b m z (momentOrder H) (base H) (periodRatio H) π D S W)
    (hW : ∀ l : Time, (l:ℝ) ∈ Icc ((T:ℝ)/periodRatio H) (2*T) →
      0 < W l ∧ 0 ≤ W T ∧ (periodRatio H)^4*W T < (periodRatio H)^10*(⌈W l⌉₊:ℝ))
    (d : ℕ) (hd : d < 100*H) :
    let G := rampTail b m z (momentOrder H) ∘ recordScore T u
    childEnergy ρ tape G (length H T d) (length H T (d+1)) (count H d) (arity H) ≤
      C*(base H)^(-(10:ℝ))*π*(S T)^2 := by
  intro G
  let s := length H T d
  let l := length H T (d+1)
  let A := base H
  let j := count H d
  let n := arity H
  have ht : (j:Time)*s = T := horizon H d T
  have hs : (n:Time)*l = s := refine_length H d T
  have hs' : (s:ℝ) = (l:ℝ)*A^2000 := by
    have h : (arity H:ℝ)*(l:ℝ) = s := by exact_mod_cast hs
    rw [← h,arity_cast,mul_comm]
  have hn : (j:ℝ)*n ≤ periodRatio H := by
    unfold j n
    rw [← Nat.cast_mul,← grid]
    exact (grid_bounds hd).2
  have hN := interval (show d+1 ≤ 100*H from hd) T
  have hA : 1 ≤ A := (StripDivision.scale (Nat.cast_nonneg H)).1
  have hq : 8 ≤ momentOrder H := by
    unfold momentOrder
    exact le_trans (by norm_num : (8:ℝ) ≤ 204000) (high_power (by linarith) (by decide))
  have hq' : 0 < momentOrder H := by linarith
  have hf := factor hH
  have hcomp (e : ℕ) (he : e ≤ 100*H) :
      0 < S (length H T e) ∧ A^2*S (length H T e) ≤ 2*S T ∧
        A^2*S (length H T e) < z / momentOrder H := by
    obtain ⟨hy',_,h₁⟩ := ratios hy he (length_range he T).1
    exact ⟨hy',compare hA hq' hy' hw.lower hf h₁⟩
  obtain ⟨hp,hb,_⟩ := hcomp (d+1) hd
  obtain ⟨hw₁,hw₀,hcut⟩ := hW l hN
  have hK : ((period H^10:ℕ):ℝ) = (periodRatio H)^10 := by rw [Nat.cast_pow,period_cast]
  have hL := shifts_ok H ⌈W l⌉₊
  have hi := count_pos H d
  have hk := arity_pos H
  have he : ((j*n:ℕ):Time)*l = T := by rw [Nat.cast_mul,mul_assoc,hs,ht]
  refine hu j n ⌈W l⌉₊ ((2^H:ℕ)^300) (period H^10) T s l
    (by exact_mod_cast hy.time) hi hk ht hs (arity_cast H) hn hL.1 hK.le
    α ρ hc v a u (leftRate v u) b m z (momentOrder H) π (S T) (S l) (A^2*S s)
    (W T) (W l) hw.positive hq hπ hy.main hp hb (next_ratio hd hy) (hcomp d hd.le).2.2
    hw₁ (Nat.le_ceil _) hw₀ (by rw [hK];exact hcut) hw.mom ?_ ?_
    (fun i hi' => hw.change s (length_range hd.le T).1 i j hi' ht)
    (children hw ht hs hN.1)
    (fun x hx => hw.shifts s l hN.1 hs' j hi ht _ (hL.2 x hx))
    (hr l hN _ (Nat.mul_pos hi hk) he)
  · simpa only [Nat.cast_ofNat] using hw.sides 2 (by constructor <;> decide)
  · simpa only [Nat.cast_ofNat] using hw.sides 3 (by constructor <;> decide)

end StripChoices

end TetrominoDeposition.Cell
