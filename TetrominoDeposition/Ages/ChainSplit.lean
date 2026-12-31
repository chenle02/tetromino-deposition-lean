/-
Le Chen. Separating the final piece of a chain in moving coordinates. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.ChainSplitCost

@[expose] public section
noncomputable section

namespace TetrominoDeposition.Ages.Diagram

open Graphical Cell

variable {Ω : Type*} [MeasurableSpace Ω] {X : Diagram Ω} {ω : Ω}
  {a r u w l ξ B z : ℝ} {F : Finset ℤ}

lemma chain_split (hn : good (X.N ω)) (hd : exactDepth (X.N ω))
    (ha : 0 ≤ a) (hr : 0 ≤ r) (hl : 0 < l) (hB : 0 < B) (hw : |w-u| ≤ l/4)
    (hF : ∀ i ∈ F, ∀ j ∈ F, (i : ℝ)-j ≤ B/l)
    (h : ω ∈ X.chainHigh (a+r) w (X.speed u+(w-u)*ξ) B z F) :
    ∃ (n : ℕ) (j : ℤ), ω ∈ X.chainHigh a w (X.speed u+(w-u)*ξ) B
      (z-(n : ℝ)-2+|(j : ℝ)|/4) (shiftBox F (B/l) (ξ*r) j) ∩ X.chainPiece a u r l ξ B F n := by
  obtain ⟨y,hy,hz⟩ := h
  obtain ⟨x,q,hq,he⟩ := score_cut (a := 0) hn hd le_rfl ha hr w y
  rw [zero_add] at hq
  rw [← he] at hz
  obtain ⟨j,hx⟩ := shiftBox_cover F (div_pos hB hl) (ξ*r) x
  obtain ⟨n,hn',hb⟩ := chain_reward_bin hB
    (q + (u-w)*((x : ℝ)-y) - r*X.speed u + l/2*|(x : ℝ)-y-ξ*r|)
  refine ⟨n,j,⟨x,hx,chain_split_cost hl hB hw hF hy hx hb hz⟩,?_⟩
  exact hn'.imp_right fun hlt => ⟨y,hy,x,_,hq.tilt u,hlt⟩

end TetrominoDeposition.Ages.Diagram
