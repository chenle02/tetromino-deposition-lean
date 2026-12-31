/-
Compare a finite tree with any deterministic solution, possibly started
earlier. At a split time s we query only (s,t], starting at the value
already reached at s. This proves composition and pathwise uniqueness.
-/
module

public import TetrominoDeposition.Graphical.Dynamics

@[expose] public section
noncomputable section

open Function Filter Set
open scoped Topology

namespace TetrominoDeposition.Graphical

variable {A : Type} [TopologicalSpace A] [T2Space A] {F : Rule A}
  {n : Counts} {b : Marks} {h : Profile A} {H : Time → Profile A}
  {r s t : Time} {x : ℤ} {w : Set Time} {y : A}

lemma Answer.agrees (hy : Answer F n b s (H s) x w y)
    (hF : Reads F) (hn : regular n) (sol : Solution F n b r h H)
    (hrs : r ≤ s) (hst : s ≤ t)
    (same : ∀ u, cover n b x u → (u ∈ w ↔ u ∈ Ioc s t)) :
    y = H t x := by
  induction hy generalizing t with
  | @leaf x w no =>
    exact sol.2.2.1 x s t hrs hst fun u hu hc => no u ((same u hc).mpr hu) hc
  | @node x w u a g l v child ih =>
    have hu := (same _ l.covers).mp l.mem
    have he := sol.2.2.1 x u t (hrs.trans hu.1.le) hu.2 (by
      intro q hq hc
      exact hq.1.not_ge (l.maximal q ((same q hc).mpr ⟨hu.1.trans hq.1, hq.2⟩) hc))
    have update := sol.2.2.2 u (hrs.trans_lt hu.1) a g l.fire (x-a) l.hit
    rw [add_sub_cancel] at update
    rw [← he, update]
    refine hF g (x-a) l.hit _ _ fun c hc => ?_
    have hne := nhdsLT_neBot_of_exists_lt ⟨s, hu.1⟩
    symm
    apply leftLim_eq_of_tendsto
    apply tendsto_nhds_of_eventually_eq
    filter_upwards [open_window hn b (a+c) s u,
      (lt_mem_nhds hu.1).filter_mono nhdsWithin_le_nhds] with q hq hsq
    exact (ih c hc hsq.le hq).symm

theorem from_split (hF : Reads F) (hn : good n) (sol : Solution F n b r h H)
    (hrs : r ≤ s) (hst : s ≤ t) :
    H t = flow F n b s (H s) t := by
  funext x
  exact ((flow_answer hF hn b s (H s) t x).agrees hF hn.1 sol hrs hst
    (fun _ _ => Iff.rfl)).symm

theorem flow_unique (hF : Reads F) (hn : good n) (sol : Solution F n b s h H) :
    H = flow F n b s h := by
  funext t
  rcases le_total t s with ht | ht
  · exact (sol.1 _ ht).trans (flow_init hF hn.1 b h ht).symm
  · have he := from_split hF hn sol le_rfl ht
    rwa [sol.1 s le_rfl] at he

theorem flow_comp (hF : Reads F) (hn : good n) (b : Marks) (h : Profile A)
    (hrs : r ≤ s) (hst : s ≤ t) :
    flow F n b r h t = flow F n b s (flow F n b r h s) t :=
  from_split hF hn (flow_solution hF hn b r h) hrs hst

end TetrominoDeposition.Graphical
