/-
Le Chen. Fill gaps in a sequence of required launches by stays. Book, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.ConditionalLow.Request
public import TetrominoDeposition.Ring.DyadicBox.Extend

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Ring.Shortfall

open Graphical Confined Box Lift

variable {n : Counts} {m : Cell.Bits} {s t a u : Time} {e : Bool} {x y q : ℤ}
  {V : Set ℤ}

lemma stream_launch (hn : regular n)
    (hi : Cell.fieldOf n m (x,e) a < Cell.fieldOf n m (x,e) t) :
    ∃ u ∈ Ioc a t, fires n (Cell.marks m) x u (Cell.cell e) := by
  have hs := ((Cell.decomposition n hn m).2 e).1
  change Cell.stream e n m x a < Cell.stream e n m x t at hi
  obtain ⟨hr,hb⟩ := (Cell.stream_ring hn m e).mp (arrival_spec hs hi).1
  exact ⟨_,⟨before_arrival hs hi le_rfl,arrival_horizon _ _ _ _⟩,
    hr,congrArg Cell.cell hb⟩

/-- Above the earlier route, stay until the instant just before the
required launch. Stays leave the exact set of visited lifts unchanged. -/
lemma fill_before (hn : regular n) (hs : s ≤ a) (hu : a < u)
    (path : traceLine n m s (Ioc s a) x y q V) :
    ∃ r, q ≤ r ∧ traceLine n m s (Ioo s u) x y r V := by
  obtain ⟨p,hp,hstay⟩ := stays hn m x (show Ioo a u ⊆ Ioc a u from Ioo_subset_Ioc_self)
  have h := trace_join hs Ioo_subset_Ioi_self hstay path
  rw [Ioc_union_Ioo_eq_Ioo hs hu,singleton_union,insert_eq_of_mem path.mem] at h
  exact ⟨q+p,le_add_of_nonneg_right hp,h⟩

lemma realize (hn : regular n) (hst : s ≤ t) {cs : List ℤ}
    (h : request (Cell.fieldOf n m) s cs t x q) :
    ∃ y r, q ≤ r ∧ traceLine n m s (Ioc s t) x y r (seen x (visits x cs)) := by
  induction cs generalizing x q t with
  | nil =>
    rw [request] at h
    subst q
    obtain ⟨p,hp,hstay⟩ := stays hn m x (Subset.refl (Ioc s t))
    exact ⟨x,p,hp,by simpa only [visits,show seen x [] = {x} by simp [seen]] using hstay⟩
  | cons c cs ih =>
    rw [request] at h
    obtain ⟨e,b,hc,hs,_,hi,hrest⟩ := h
    obtain ⟨u,hu,hfire⟩ := stream_launch hn hi
    have hsu := hs.trans_lt hu.1
    obtain ⟨y,l,hl,early⟩ := ih hs hrest
    obtain ⟨p,hp,mid⟩ := fill_before hn hs hu.1 early
    have last : Last n (Cell.marks m) x (Ioc s u) u x (Cell.cell e) :=
      ⟨⟨hsu,le_rfl⟩,hfire,by simp [(Cell.cell_data _).1],fun _ hz _ => hz.2⟩
    let r := p + weight (Cell.cell e) 0 c
    have hpath : traceLine n m s (Ioc s u) x y r (seen x (visits x (c::cs))) := by
      refine (route_hit hn last).mpr ⟨c,hc,seen (x+c) (visits (x+c) cs),?_,?_⟩
      · simpa only [r,add_sub_cancel_right] using mid
      · rw [visits,seen_cons]
    obtain ⟨z,hz,path⟩ := extend_segment hn le_rfl hsu.le hu.2 Ioo_subset_Ioc_self
      Ioc_subset_Icc_self (fun he => (he.1.ne rfl).elim)
      ((segment_ordinary _ _ _ _ _ _ _ _).mpr hpath)
    exact ⟨y,z,((sub_le_iff_le_add.mp (hl.trans hp))).trans hz,path⟩

end TetrominoDeposition.Ring.Shortfall
