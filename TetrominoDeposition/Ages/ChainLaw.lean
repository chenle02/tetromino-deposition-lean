/-
Le Chen. Tail of a full piece and independence at the deterministic join. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.ChainPiece
public import TetrominoDeposition.Ages.ReadScore

@[expose] public section
noncomputable section

open MeasureTheory Set Filter

namespace TetrominoDeposition.Ages.Diagram

open Cell

universe v

variable {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω} {Y : Ω → ClockField}
  {a u r l ξ B : ℝ} {F : Finset ℤ}

lemma chainPiece_bound (ht : X.BoxTail u r l ξ B) (ha : 0 ≤ a) (hr : 0 ≤ r)
    (hF : ∀ i ∈ F, ∀ j ∈ F, (i:ℝ)-j ≤ B/l) (n : ℕ) :
    X.law.real (X.chainPiece a u r l ξ B F n) ≤ Real.exp 6 * Real.exp (-(n:ℝ)) := by
  by_cases hn : n = 0
  · subst n
    simp only [chainPiece, true_or, ofPred_true, probReal_univ, Nat.cast_zero, neg_zero,
      Real.exp_zero, mul_one, Real.one_le_exp_iff]
    norm_num
  refine (measureReal_mono ?_).trans
    (ht (a+r) r ⟨hr, le_rfl⟩ (le_add_of_nonneg_left ha) n F hF)
  intro ω hω
  obtain ⟨y, hy, x, q, hx, hq⟩ := hω.resolve_left hn
  exact ⟨r, ⟨hr, le_rfl⟩, y, hy, x, q, by rwa [add_sub_cancel_right], hq⟩

lemma chainPiece_reads (hs : X.Sees Y a r) (hk : X.KernelInput) (ha : 0 ≤ a) (hr : 0 ≤ r)
    (u l ξ B : ℝ) (F : Finset ℤ) (n : ℕ) : X.Reads Y (X.chainPiece a u r l ξ B F n) := by
  by_cases hn : n = 0
  · simp only [chainPiece, hn, true_or, ofPred_true]
    exact ⟨univ, MeasurableSet.univ, Eventually.of_forall fun _ => Iff.rfl⟩
  simp only [chainPiece, hn, false_or]
  refine reads_bex fun y _ => reads_exists fun x => ?_
  exact hs.test hk ha hr u x y
    (fun q => (n:ℝ)*B < q - r*X.speed u + l/2 * |(x:ℝ) - y - ξ*r|)

lemma chainHigh_reads (hs : X.Sees Y 0 a) (hk : X.KernelInput) (ha : 0 ≤ a)
    (w V B z : ℝ) (E : Finset ℤ) : X.Reads Y (X.chainHigh a w V B z E) := by
  unfold chainHigh
  refine reads_bex fun y _ => hs.score hk le_rfl ha w y (fun b => z*B < b - a*V) ?_
  exact fun _ _ h h' => h'.trans_le (sub_le_sub h le_rfl)

lemma chain_indep (h : LineInput.{v}) (hk : X.KernelInput) (ha : 0 ≤ a) (hr : 0 ≤ r)
    (u l ξ B w V z : ℝ) (F E : Finset ℤ) (n : ℕ) :
    X.law.real (X.chainHigh a w V B z E ∩ X.chainPiece a u r l ξ B F n) =
      X.law.real (X.chainHigh a w V B z E) * X.law.real (X.chainPiece a u r l ξ B F n) := by
  have hp := X.past_sees h le_rfl ha (zero_add a).le
  have hf := X.future_sees h hk ha le_rfl r
  exact (chainHigh_reads hp hk ha w V B z E).indep
    (chainPiece_reads hf hk ha hr u l ξ B F n) (X.clock_cut h a).2.2

end TetrominoDeposition.Ages.Diagram
