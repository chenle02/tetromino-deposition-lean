/-
Le Chen. A window has enough letters, and a regular word with enough letters has many complete
layers in long runs. The first is a statement, the second is proved. This gives the number V
of BoxSum.
-/
module

public import TetrominoDeposition.Mix.BoxSumTarget
public import TetrominoDeposition.Cell.WindowSpacingTarget

@[expose] public section
noncomputable section

open MeasureTheory

namespace TetrominoDeposition.Mix

open Graphical Cell Competition

universe v

/-- **Enough letters**, for every fraction: outside probability e^(-c L h) the window (s,t] of
length h has at least half of its mean number L h of letters in a box of L sites. -/
def ManyLetters : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ (α : unitInterval) (Ω : Type v) [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (N : Ω → Counts) (B : Ω → Bits),
    MarkedClocks α P N B → ∀ (d : ℤ) (L : ℕ) [NeZero L] (s t : Time), s ≤ t →
      P.real {ω | ((windowWord d L (N ω) (B ω) s t).length : ℝ) < L*((t:ℝ)-s)/2} ≤
        Real.exp (-(c*(L*((t:ℝ)-s))))

variable {ι : Type*} [Fintype ι] {r Λ : ℝ}

/-- A run loses at most r + 1 layers to rounding and to the threshold. -/
lemma long_layers [Nonempty ι] (hr : 0 ≤ r) (n : ι → ℕ) :
    runMean n ≤ longLayers r n+(r+1) := by
  unfold longLayers
  split_ifs with h
  · have hc : 0 < Fintype.card ι := Fintype.card_pos
    have h₁ := Nat.lt_div_mul_add (a:=∑ i, n i) hc
    have h₂ : ((∑ i, n i : ℕ):ℝ) ≤ (trials n+1)*Fintype.card ι := by
      have : ∑ i, n i ≤ (trials n+1)*Fintype.card ι := by
        unfold trials
        rw [add_mul,one_mul]
        exact h₁.le
      exact_mod_cast this
    have h₃ : runMean n ≤ trials n+1 := (div_le_iff₀ (by exact_mod_cast hc)).2 h₂
    linarith
  · push_cast
    linarith [not_le.1 h]

/-- **Complete layers of a regular word** W: the letters per site, less a loss of order Λ L r. -/
theorem word_layers [DecidableEq ι] [Nonempty ι] (hr : 0 ≤ r) (W : List (ι × Bool))
    (h : RegularShape Λ r (shape W)) :
    (W.length:ℝ)/Fintype.card ι-Λ-(Λ*Fintype.card ι+1)*(r+1) ≤
      longLayers r (shape W).1+((shape W).2.map fun q => (longLayers r q.2 : ℝ)).sum := by
  have hc : (0:ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos (α:=ι)
  have hs (t : List (ι × (ι → ℕ))) : (t.map fun q => runMean q.2).sum ≤
      (t.map fun q => (longLayers r q.2 : ℝ)).sum+t.length*(r+1) := by
    induction t with
    | nil => simp
    | cons p t ih =>
      have := long_layers hr p.2
      simp only [List.map_cons,List.sum_cons,List.length_cons]
      push_cast
      linarith
  have hm (t : List (ι × (ι → ℕ))) : (((t.map fun q => ∑ i, q.2 i).sum : ℕ) : ℝ) =
      Fintype.card ι*(t.map fun q => runMean q.2).sum := by
    induction t with
    | nil => simp
    | cons p t ih =>
      simp only [List.map_cons,List.sum_cons]
      push_cast at ih ⊢
      rw [ih,mul_add]
      congr 1
      unfold runMean
      push_cast
      field_simp
  have hw : (W.length:ℝ) = Fintype.card ι*(runMean (shape W).1+
      ((shape W).2.map fun q => runMean q.2).sum)+(shape W).2.length := by
    have h₁ : (W.length:ℝ) = (((∑ i, (shape W).1 i : ℕ):ℝ)+
        (((shape W).2.map fun q => ∑ i, q.2 i).sum : ℕ))+(shape W).2.length := by
      exact_mod_cast word_size W
    rw [h₁,hm,mul_add]
    congr 2
    unfold runMean
    field_simp
  have h₁ := long_layers hr (shape W).1
  have h₂ := hs (shape W).2
  have h₃ := h.2.2
  have h₄ := mul_le_mul_of_nonneg_right h₃ (by linarith : 0 ≤ r+1)
  have h₅ : (W.length:ℝ)/Fintype.card ι = runMean (shape W).1+
      ((shape W).2.map fun q => runMean q.2).sum+(shape W).2.length/Fintype.card ι := by
    rw [hw]
    field_simp
  have h₆ : ((shape W).2.length:ℝ)/Fintype.card ι ≤ Λ := (div_le_iff₀ hc).2 h₃
  rw [h₅]
  linarith

end TetrominoDeposition.Mix
