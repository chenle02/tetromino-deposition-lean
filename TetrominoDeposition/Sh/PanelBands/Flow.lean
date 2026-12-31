/-
Le Chen. Square V.3. A light fractional cover or disjoint square crossings. Book, Chapters 16
and 20. Adapted from Shells.Interior.FlowFractional, PackTotal and FlowProof.
-/
module

public import TetrominoDeposition.Sh.PanelBands.FlowRound
public import TetrominoDeposition.Shells.Interior.FlowDual
public import TetrominoDeposition.Shells.Interior.FlowVertex
public import TetrominoDeposition.Shells.Interior.PackCapacity
public import TetrominoDeposition.Shells.Interior.PackOffset

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Set

namespace TetrominoDeposition.Sh.PanelBands

open Shells
open Cell (AxisZ)
open Shells.Interior (Vertex vertices vertices_finite flow_dual)
open Shells.Interior.Pack (Strip offset offset_mem apart_of_vertices)

namespace Flow

lemma fractional {X : AxisZ} (h : RegularAxis X) {J : Set ℤ} (hJ : J.Finite)
    (a b v d : ℝ) {k : ℕ} (hk : 0 < k) :
    Light a b v d J X k ∨
    ∃ (ι : Type) (_ : Fintype ι) (p : ι → History) (m : ι → ℝ),
      (∀ j, BoxCrossing v a b d J X (p j)) ∧ (∀ j, 0 ≤ m j) ∧
      (∑ j, m j) = k ∧ ∀ c i, Vertex a b J X c i →
        (∑ j, if (p j).site c = i then m j else 0) ≤ 1 := by
  classical
  let V := vertices a b J X
  let : Fintype V := (vertices_finite h hJ a b).fintype
  let P := {p | BoxCrossing v a b d J X p}
  let x := fun (p : P) (i : V) => p.1.site i.1.1 = i.1.2
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  rcases flow_dual x k hk' with ⟨w,hw,ht,hs⟩ | ⟨ι,I,p,m,hm,ht,hcap⟩
  · left
    let e := (Fintype.equivFin V).symm
    refine ⟨Fintype.card V,fun j => (e j).1.1,fun j => (e j).1.2,
      fun j => w (e j),fun j => ⟨(e j).2,hw (e j)⟩,?_,?_⟩
    · exact (Fintype.sum_equiv e _ w fun _ => rfl).trans_lt ht
    · intro p hp
      refine (hs ⟨p,hp⟩).trans_eq ?_
      exact (Fintype.sum_equiv e _ _ fun _ => rfl).symm
  · right
    exact ⟨ι,I,fun j => (p j).1,m,fun j => (p j).2,hm,ht,fun c i hci => hcap ⟨(c,i),hci⟩⟩

/-- A single offset preserves the bound on total cost. Unit capacity at each
vertex separates the paths at all the layers of the band. -/
lemma Round.packed {ι : Type} [Fintype ι] {X : AxisZ} {J : Set ℤ} {p : ι → History}
    {m : ι → ℝ} {a b d v : ℝ} {k : ℕ} (hr : Round X J m p v (before a) (after b))
    (ht : (∑ i, m i) = k)
    (hcap : ∀ c x, Vertex a b J X c x → (∑ i, if (p i).site c = x then m i else 0) ≤ 1)
    (hc : (∑ i, m i * Refill.cost v ((p i).restrict (before a) (after b))) ≤ k*d) :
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

end Flow

/-- For square paths each recorded step pays one, including jumps. If no
cover has mass below k then k disjoint crossings meet the total budget. -/
theorem bandFlow : BandFlow := by
  intro X hx hc a b _ J hJ v d k hk
  rcases Flow.fractional hx hJ a b v d hk with h | ⟨ι,I,p,m,hp,hm,ht,hcap⟩
  · exact .inl h
  right
  have hs : Strip X J p (before a) (after b) := by
    refine ⟨fun i => (hp i).1.1.1,fun i => (hp i).2,.inl rfl,.inr (.inl rfl),?_⟩
    intro i
    obtain ⟨hi,ha,hb⟩ := (hp i).1.1
    rw [← ha,← hb]
    exact ⟨le_rfl,hi.2.2.1,le_rfl⟩
  refine (Flow.round hs hx hc hm v).packed ht hcap ?_
  calc
    _ ≤ ∑ i, m i * d := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [Flow.full_cost (hp i).1.1]
      exact mul_le_mul_of_nonneg_left (hp i).1.2 (hm i)
    _ = _ := by rw [← Finset.sum_mul,ht]

end TetrominoDeposition.Sh.PanelBands
