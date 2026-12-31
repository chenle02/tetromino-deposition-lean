/-
Le Chen. The path tail for a deterministic piece of any shorter duration. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.SpreadCover
public import TetrominoDeposition.Ages.SpreadLaw

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace TetrominoDeposition.Ages.Diagram

variable {Ω : Type*} [MeasurableSpace Ω] {X : Diagram Ω}
  {k K u r l D ξ a p z : ℝ}

lemma tails_piece (hk : X.KernelInput) (ht : X.Tails k K u r l D ξ)
    (hr : 0 ≤ r) (hl : 0 < l) (hD : 0 < D) (ha : 0 ≤ a)
    (hp : p ∈ Icc 0 r) (hz : 1 ≤ z) (F : Finset ℤ)
    (hF : ∀ i ∈ F, ∀ j ∈ F, (i:ℝ)-j ≤ D/l) :
    X.law.real {ω | ∃ y ∈ F, ∃ x q, X.HasScore a p u x y ω q ∧
      z*D < q - p*X.speed u + l/2 * |(x:ℝ)-y-ξ*p|} ≤ K*Real.exp (-k*z) := by
  obtain ⟨i,j,hij,hb,hs⟩ : ∃ i j : ℤ, i ≤ j ∧ (j:ℝ)-i ≤ D/l ∧
      ∀ y ∈ F, y ∈ Icc i j := by
    rcases F.eq_empty_or_nonempty with he | he
    · exact ⟨0,0,le_rfl,by rw [sub_self]; exact (div_pos hD hl).le,by simp [he]⟩
    exact ⟨F.min' he,F.max' he,F.min'_le _ (F.max'_mem he),
      hF _ (F.max'_mem he) _ (F.min'_mem he),
      fun y hy => ⟨F.min'_le _ hy,F.le_max' _ hy⟩⟩
  rw [spread_law hk ha hr hp.1 u F
    (fun x y q => z*D < q - p*X.speed u + l/2 * |(x:ℝ)-y-ξ*p|)]
  refine (measureReal_mono ?_).trans
    ((ht (r+p) (le_add_of_nonneg_right hp.1) z hz).1 i j hij hb)
  rintro ω ⟨y,hy,x,q,hq,he⟩
  exact ⟨p,hp,y,hs _ hy,x,q,by rwa [add_sub_cancel_right],he⟩

end TetrominoDeposition.Ages.Diagram
