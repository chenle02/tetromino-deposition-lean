/-
Le Chen. Apply the two scalar comparisons on the test space. Book, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.FixedVariances.Readout
public import TetrominoDeposition.Ring.FixedVariances.Scales

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Ring.FixedVariances

open Graphical Crossover

variable {L : ℕ} [NeZero L] {S : Type u} [MeasurableSpace S]

def rows (P : Measure S) (H : S → Surface L) (B : ℝ → ℝ) (T t k K : ℝ) : Prop :=
  let V := variance (fun ω => H ω 0) P
  let U := variance (mean ∘ H) P
  let W := (B t)^2
  let l := (L:ℝ)
  (t ≤ T → bounds k K V W ∧ bounds k K U (W^2/l)) ∧
    (T ≤ t → bounds k K V (l*t/T) ∧ bounds k K U (l*t/T))

lemma on_test {α : unitInterval} {B : ℝ → ℝ} {c C ε k K T : ℝ}
    (h : Comparison.{u} α c C ε k K) (hL : 6 ≤ L)
    {P : Measure S} [IsProbabilityMeasure P] {Z : S → Stream L}
    (hz : IID P (letterLaw L (Cell.cellLaw α)) Z)
    {n : ℕ} {J : S → ℕ} (mj : Measurable J) (hi : IndepFun J Z P)
    (hj : HasLaw J (poissonMeasure n) P)
    (hT : 1 ≤ T) (ha : 0 < B T) (he : (B T)^2 = (L:ℝ)) :
    let t := (n:ℝ)/L
    1 ≤ t → 0 < B t →
    (t ≤ T → (B t)^2 ≤ (L:ℝ) ∧ Real.sqrt t / (B t)^2 ≤ ε) →
    (T ≤ t → Real.sqrt T / L ≤ ε) →
    PoissonEstimates.table P (fun ω => height (Z ω) (J ω)) B T t c C →
    rows P (fun ω => height (Z ω) n) B T t k K := by
  intro t ht hb early late tab
  obtain ⟨_,_,_,hx,hy,e,l⟩ := tab
  have col := h L hL S P Z hz n J mj hi hj (fun v => v 0) (.inr ⟨0,rfl⟩)
  have avg := h L hL S P Z hz n J mj hi hj mean (.inl rfl)
  have ht' := zero_lt_one.trans_le ht
  have hT' := zero_lt_one.trans_le hT
  have hl : (0:ℝ) < L := Nat.cast_pos.mpr (NeZero.pos L)
  constructor
  · intro htT
    obtain ⟨_,hv,hu,bx,by'⟩ := e htT
    obtain ⟨hw,hs⟩ := early htT
    obtain ⟨ex,ey⟩ := early_error ht'.le hb hw hs
    rw [← mean_square] at hu ⊢
    rw [mul_div_assoc] at by'
    exact ⟨col _ hb ex hv hx bx, avg ((B t)^2 / Real.sqrt L) (by positivity) ey hu hy by'⟩
  · intro hTt
    obtain ⟨_,hv,hu,bx,by'⟩ := l hTt
    have er := late_error ht'.le hT' ha he (late hTt)
    have hd := mul_pos ha (Real.sqrt_pos.mpr (div_pos ht' hT'))
    rw [← late_square he (div_nonneg ht'.le hT'.le)] at hv hu ⊢
    rw [mul_assoc] at bx by'
    exact ⟨col _ hd er hv hx bx, avg _ hd er hu hy by'⟩

end TetrominoDeposition.Ring.FixedVariances
