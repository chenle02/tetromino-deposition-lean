/-
Le Chen. Choose disjoint quantiles without increasing total cost. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Interior.PackCapacity
public import TetrominoDeposition.Shells.Interior.PackOffset
public import TetrominoDeposition.Shells.Interior.PackRound

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Shells.Interior

namespace Pack

open Cell (AxisZ)

variable {ι : Type} [Fintype ι] {X : AxisZ} {J : Set ℤ} {p : ι → History}
  {m : ι → ℝ} {a b d v : ℝ} {k : ℕ}

lemma Round.packed (hr : Round X J m p v (before a) (after b))
    (ht : (∑ i, m i) = k)
    (hcap : ∀ c x, Vertex a b J X c x → (∑ i, if (p i).site c = x then m i else 0) ≤ 1)
    (hc : (∑ i, m i * ((p i).restrict (before a) (after b)).cost v) ≤ k*d) :
    Packed a b v d J X k := by
  obtain ⟨F,hf,he,hr⟩ := hr
  rw [ht] at he hr
  obtain ⟨t,ht',hs⟩ := offset hf k
  choose q hq hqJ hcost hsite using (fun i : Fin k => hr _ (offset_mem ht' i))
  refine ⟨q,fun i => ⟨hq i,hqJ i⟩,?_,?_⟩
  · intro i j hne
    apply apart_of_vertices (hq i) (hq j) (hqJ i) (hqJ j)
    intro c hh hv h
    have hj := hsite j c hh
    rw [← h] at hj
    exact hne ((hsite i c hh).same_index hj (hcap _ _ hv))
  · exact (Finset.sum_congr rfl (fun i _ => (hcost i).symm)).trans_le
      (hs.trans (he.trans_le hc))

end Pack

end TetrominoDeposition.Shells.Interior
