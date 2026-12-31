/-
Le Chen. P:sh-chord A4c. Apply the marked bound on one grid and its refinement. Book, Chapters
14 and 20. Adapted from Cell/StripChoicesChildren, StripChoicesPieces and StripChoicesApply.
-/
module

public import TetrominoDeposition.Sh.Chord.MedianIteration.Iterate.Witness

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Sh.Link.Marked.Iterate

open Graphical Cell
open Cell.Chord hiding Film frames flags tape childChanges

/-- The quantified division estimate at the chosen scale H. -/
def DivisionAt (D₀ C₀ C H : ℝ) : Prop :=
  let A := base H
  let R := periodRatio H
  ∀ (j n W L K : ℕ) (T s l : Time),
    0 < T → 0 < j → 0 < n → (j:Time)*s = T → (n:Time)*l = s →
    (n:ℝ) = A^2000 → (j:ℝ)*n ≤ R →
    A^300 ≤ 2*(L:ℝ)+1 → (K:ℝ) ≤ R^10 →
    ∀ (μ : Measure Mark) [IsProbabilityMeasure μ] (ρ : Measure Film) [IsProbabilityMeasure ρ],
      Inputs μ ρ frames flags →
      ∀ (v : ℝ → ℝ) (m₀ r u ν : ℝ) (b : Bool) (m z q π S S₁ M w₀ w₁ : ℝ),
        let B := A^2*S₁
        let Y := recordScore T (m₀+u) ∘ tape
        let G := rampTail b m z q ∘ recordScore T (m₀+u)
        let X := G ∘ tape
        let t := fun i : ℕ => (i:Time)*s
        let a := fun i (k : ℕ) => t i + (k:Time)*l
        0 < z → 8 ≤ q → 0 < π → 0 < S → 0 < S₁ →
        B ≤ 2*S → (j:ℝ)*n*S₁^2 ≤ 4*S^2 → M < z/q →
        0 < w₁ → w₁ ≤ W → 0 ≤ w₀ → R^4*w₀ + 4 < (K:ℝ)*W →
        rampMoment ρ X z q π D₀ S →
        sideMass ρ Y b m ((1-2/q)*z) ≤ D₀*π →
        sideMass ρ Y b m ((1-3/q)*z) ≤ D₀*π →
        (∀ i < j, childChanges ρ μ T (t i) s (m₀+u) b m z q M R π D₀ S) →
        (∀ i < j, ∀ k < n, childChanges ρ μ T (a i k) l (m₀+u) b m z q B R π D₀ S) →
        (∀ x ∈ shifts L,
          let Z := fun i => G ∘ slideRecord (t i) s (x*(W:ℤ)) ∘ tape
          (∑ i ∈ Finset.range j, ∫ f, (X f - Z i f)^2 ∂ρ) ≤
            D₀*A^(-(590:ℝ))*S^2*π) →
        (∃ F : Set Film, MeasurableSet F ∧ ρ.real F ≤ R^(-(12000:ℝ))*π ∧
          ∀ f ∉ F, markControl (frames f) (flags f) v m₀ r u ν
            C₀ A R S₁ w₁ w₀ T l (j*n)) →
        childEnergy ρ tape G s l j n ≤ C*A^(-(10:ℝ))*π*S^2

/-- The range event uses the same left supporting slope for every partition. -/
def Ranges (ρ : Measure Film) (T : Time) (v : ℝ → ℝ) (m₀ a u C₀ A R π : ℝ)
    (S W : Time → ℝ) : Prop :=
  ∀ l : Time, (l:ℝ) ∈ Icc ((T:ℝ)/R) (2*T) → ∀ j : ℕ, 0 < j → (j:Time)*l = T →
    ∃ F : Set Film, MeasurableSet F ∧ ρ.real F ≤ R^(-(12000:ℝ))*π ∧
      ∀ f ∉ F, markControl (frames f) (flags f) v m₀ a u (leftRate v u)
        C₀ A R (S l) (W l) (W T) T l j

lemma children {μ : Measure Mark} [IsProbabilityMeasure μ] {ρ : Measure Film}
    {T s l : Time} {u : ℝ} {b : Bool} {m z q A R π D : ℝ} {S W : Time → ℝ}
    (hw : Witness μ ρ T u b m z q A R π D S W)
    {j n : ℕ} (ht : (j:Time)*s = T) (hs : (n:Time)*l = s)
    (hr : (T:ℝ)/R ≤ (l:ℝ)) :
    ∀ i < j, ∀ k < n,
      childChanges ρ μ T ((i:Time)*s+(k:Time)*l) l u b m z q (A^2*S l) R π D (S T) := by
  intro i hi k hk
  have hh := Nat.mul_le_mul_right n (show i+1 ≤ j from hi)
  rw [Nat.add_mul,one_mul] at hh
  have hk' := (Nat.add_lt_add_left hk (i*n)).trans_le hh
  have he : ((j*n:ℕ):Time)*l = T := by rw [Nat.cast_mul,mul_assoc,hs,ht]
  have hd := hw.change l hr (i*n+k) (j*n) hk' he
  rw [Nat.cast_add,Nat.cast_mul,add_mul,mul_assoc,hs] at hd
  exact hd

lemma apply_division {H : ℕ} {μ : Measure Mark} [IsProbabilityMeasure μ]
    {ρ : Measure Film} [IsProbabilityMeasure ρ] {T : Time} {v : ℝ → ℝ} {m₀ a u : ℝ} {b : Bool} {m z π D C₀ C : ℝ} {S W : Time → ℝ}
    (hc : Inputs μ ρ frames flags)
    (hH : 2040000 ≤ (H:ℝ)) (hπ : 0 < π)
    (hu : DivisionAt D C₀ C H)
    (hy : RampScales T (periodRatio H) S)
    (hr : Ranges ρ T v m₀ a u C₀ (base H) (periodRatio H) π S W)
    (hw : Witness μ ρ T (m₀+u) b m z (momentOrder H) (base H) (periodRatio H) π D S W)
    (hW : ∀ l : Time, (l:ℝ) ∈ Icc ((T:ℝ)/periodRatio H) (2*T) →
      0 < W l ∧ 0 ≤ W T ∧ (periodRatio H)^4*W T + 4 < (periodRatio H)^10*(⌈W l⌉₊:ℝ))
    (d : ℕ) (hd : d < 100*H) :
    let G := rampTail b m z (momentOrder H) ∘ recordScore T (m₀+u)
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
  have hA : 1 ≤ A := Real.one_le_rpow (by norm_num) (Nat.cast_nonneg H)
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
    μ ρ hc v m₀ a u (leftRate v u) b m z (momentOrder H) π (S T) (S l) (A^2*S s)
    (W T) (W l) hw.positive hq hπ hy.main hp hb (next_ratio hd hy) (hcomp d hd.le).2.2
    hw₁ (Nat.le_ceil _) hw₀ (by rw [hK];exact hcut) hw.mom ?_ ?_
    (fun i hi' => hw.change s (length_range hd.le T).1 i j hi' ht)
    (children hw ht hs hN.1)
    (fun x hx => hw.shifts s l hN.1 hs' j hi ht _ (hL.2 x hx))
    (hr l hN _ (Nat.mul_pos hi hk) he)
  · simpa only [Nat.cast_ofNat] using hw.sides 2 (by constructor <;> decide)
  · simpa only [Nat.cast_ofNat] using hw.sides 3 (by constructor <;> decide)

end TetrominoDeposition.Sh.Link.Marked.Iterate
