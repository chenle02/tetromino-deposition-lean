/-
Le Chen. Full pieces centred at an arbitrary reference speed. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.ChainLaw

@[expose] public section
noncomputable section

open MeasureTheory Set Filter

namespace TetrominoDeposition.Ages.Diagram

open Cell

universe v

variable {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω} {Y : Ω → ClockField}
  {a u r l ξ B V : ℝ} {F : Finset ℤ}

/-- Only the entire interval of duration r is tested, at every deterministic start. -/
def FullTail (X : Diagram Ω) (u r l ξ B V : ℝ) : Prop :=
  ∀ a : ℝ, 0 ≤ a → ∀ z : ℝ, ∀ F : Finset ℤ,
    (∀ i ∈ F, ∀ j ∈ F, (i:ℝ)-j ≤ B/l) →
    X.law.real {ω | ∃ y ∈ F, ∃ x q, X.HasScore a r u x y ω q ∧
      z*B < q - r*V + l/2 * |(x:ℝ)-y-ξ*r|} ≤ Real.exp 6 * Real.exp (-z)

lemma BoxTail.fullTail (ht : X.BoxTail u r l ξ B) (hr : 0 ≤ r) :
    X.FullTail u r l ξ B (X.speed u) := by
  intro a ha z F hF
  refine (measureReal_mono ?_).trans
    (ht (a+r) r ⟨hr,le_rfl⟩ (le_add_of_nonneg_left ha) z F hF)
  rintro ω ⟨y,hy,x,q,hx,hq⟩
  exact ⟨r,⟨hr,le_rfl⟩,y,hy,x,q,by rwa [add_sub_cancel_right],hq⟩

def fullPiece (X : Diagram Ω) (a u r l ξ B V : ℝ) (F : Finset ℤ) (n : ℕ) : Set Ω :=
  {ω | n = 0 ∨ ∃ y ∈ F, ∃ x q, X.HasScore a r u x y ω q ∧
    (n:ℝ)*B < q - r*V + l/2 * |(x:ℝ)-y-ξ*r|}

lemma fullPiece_bound (ht : X.FullTail u r l ξ B V) (ha : 0 ≤ a)
    (hF : ∀ i ∈ F, ∀ j ∈ F, (i:ℝ)-j ≤ B/l) (n : ℕ) :
    X.law.real (X.fullPiece a u r l ξ B V F n) ≤ Real.exp 6 * Real.exp (-(n:ℝ)) := by
  by_cases hn : n = 0
  · subst n
    refine measureReal_le_one.trans ?_
    rw [Nat.cast_zero,neg_zero,Real.exp_zero,mul_one,Real.one_le_exp_iff]
    norm_num
  refine (measureReal_mono ?_).trans (ht a ha n F hF)
  exact fun _ hω => hω.resolve_left hn

lemma fullPiece_reads (hs : X.Sees Y a r) (hk : X.KernelInput) (ha : 0 ≤ a) (hr : 0 ≤ r)
    (u l ξ B V : ℝ) (F : Finset ℤ) (n : ℕ) : X.Reads Y (X.fullPiece a u r l ξ B V F n) := by
  by_cases hn : n = 0
  · simp only [fullPiece,hn,true_or,ofPred_true]
    exact ⟨univ,MeasurableSet.univ,Eventually.of_forall fun _ => Iff.rfl⟩
  simp only [fullPiece,hn,false_or]
  refine reads_bex fun y _ => reads_exists fun x => ?_
  exact hs.test hk ha hr u x y (fun q => (n:ℝ)*B < q - r*V + l/2 * |(x:ℝ)-y-ξ*r|)

lemma full_indep (h : LineInput.{v}) (hk : X.KernelInput) (ha : 0 ≤ a) (hr : 0 ≤ r)
    (u l ξ B V w W z : ℝ) (F E : Finset ℤ) (n : ℕ) :
    X.law.real (X.chainHigh a w W B z E ∩ X.fullPiece a u r l ξ B V F n) =
      X.law.real (X.chainHigh a w W B z E) * X.law.real (X.fullPiece a u r l ξ B V F n) := by
  have hp := X.past_sees h le_rfl ha (zero_add a).le
  have hf := X.future_sees h hk ha le_rfl r
  exact (chainHigh_reads hp hk ha w W B z E).indep
    (fullPiece_reads hf hk ha hr u l ξ B V F n) (X.clock_cut h a).2.2

end TetrominoDeposition.Ages.Diagram
