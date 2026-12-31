/-
Le Chen. The ordinary window and the two end decisions. Book, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.DyadicBox.Stays
public import TetrominoDeposition.Ring.DyadicBox.Concatenate

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Ring.Box

open Graphical Lift Confined

variable {n : Counts} {m : Cell.Bits} {x y q : ℤ} {V : Set ℤ} {w : Set Time}
  {p a b : Time}

lemma segment_ordinary (n : Counts) (m : Cell.Bits) (a b : Time) (x y q : ℤ) (V : Set ℤ) :
    segment n m a (Ioc a b) x y q V ↔ traceLine n m a (Ioc a b) x y q V := by
  have hi : Ioc a b ∩ Ioi a = Ioc a b := inter_eq_self_of_subset_left fun _ h => h.1
  have no : ∀ u ∈ Ioc a b ∩ {a}, ¬ring n y u :=
    fun _ h => (h.1.1.ne (mem_singleton_iff.mp h.2).symm).elim
  unfold segment
  rw [hi]
  constructor
  · rintro ⟨z,r,l,U,W,hl,he,rfl,rfl⟩
    have none : ∀ u ∈ Ioc a b ∩ {a}, ¬ring n z u :=
      fun _ h => (h.1.1.ne (mem_singleton_iff.mp h.2).symm).elim
    obtain ⟨rfl,rfl,rfl⟩ := (route_empty none).mp he
    rwa [add_zero,union_eq_self_of_subset_right (singleton_subset_iff.mpr (trace_terminal hl))]
  · intro h
    exact ⟨y,q,0,V,{y},h,(route_empty no).mpr ⟨rfl,rfl,rfl⟩,
      (add_zero _).symm,(union_eq_self_of_subset_right
        (singleton_subset_iff.mpr (trace_terminal h))).symm⟩

/-- Fill a missing upper decision by a stay. When the endpoints
coincide the part strictly above a is empty from the outset. -/
lemma close_top (hn : regular n) (hi : Ioo a b ⊆ w) (ho : w ⊆ Icc a b)
    (h : traceLine n m a (w ∩ Ioi a) x y q V) :
    ∃ r, q ≤ r ∧ traceLine n m a (Ioc a b) x y r V := by
  by_cases hb : b ∈ w
  · have eq : w ∩ Ioi a = Ioc a b := by
      ext z
      refine ⟨fun hz => ⟨hz.2,(ho hz.1).2⟩,fun hz => ⟨?_,hz.1⟩⟩
      rcases hz.2.eq_or_lt with rfl|hlt
      · exact hb
      · exact hi ⟨hz.1,hlt⟩
    exact ⟨q,le_rfl,eq ▸ h⟩
  have eq : w ∩ Ioi a = Ioo a b := by
    ext z
    exact ⟨fun hz => ⟨hz.2,((ho hz.1).2).lt_of_ne (fun he => hb (he ▸ hz.1))⟩,
      fun hz => ⟨hi hz,hz.1⟩⟩
  rw [eq] at h
  by_cases launch : b ∈ Ioc a b ∧ ring n x b
  · have hl := last_at m launch.1 (fun _ hz => hz.2) launch.2
    exact ⟨q+1,by omega,stay_step hn hl h⟩
  refine ⟨q,le_rfl,(route_window ?_).mp h⟩
  intro z hz
  exact ⟨fun hw => ⟨hw.1,hw.2.le⟩,
    fun hw => ⟨hw.1,hw.2.lt_of_ne fun he => by subst z; exact launch ⟨hw,hz⟩⟩⟩

/-- If a decision at a is present, keep that exact move before filling
the earlier gap. Otherwise stays fill the whole lower part. -/
lemma close_bottom (hn : regular n) (hp : p ≤ a) (hs : a ∈ w → p < a)
    (h : traceLine n m a (w ∩ {a}) x y q V) :
    ∃ r, q ≤ r ∧ traceLine n m p (Ioc p a) x y r V := by
  by_cases launch : a ∈ w ∧ ring n x a
  · have old := last_at m (show a ∈ w ∩ {a} from ⟨launch.1,rfl⟩)
      (fun _ hz => (mem_singleton_iff.mp hz.2).le) launch.2
    have new := last_at m (show a ∈ Ioc p a from ⟨hs launch.1,le_rfl⟩)
      (fun _ hz => hz.2) launch.2
    obtain ⟨c,hc,U,tail,rfl⟩ := (route_hit hn old).mp h
    have no : ∀ u ∈ Ioo a a, ¬ring n (x+c) u := fun _ hz => (hz.1.not_ge hz.2.le).elim
    obtain ⟨rfl,hq,rfl⟩ := (route_empty no).mp tail
    obtain ⟨r,hr,hr'⟩ := stays hn m (x+c) (show Ioo p a ⊆ Ioc p a from
      fun _ hz => ⟨hz.1,hz.2.le⟩)
    refine ⟨q+r,by omega,(route_hit hn new).mpr ⟨c,hc,_,?_,rfl⟩⟩
    rw [add_sub_right_comm,hq,zero_add]
    exact hr'
  have no : ∀ u ∈ w ∩ {a}, ¬ring n x u := by
    rintro u ⟨hu,he⟩ hr
    obtain rfl := mem_singleton_iff.mp he
    exact launch ⟨hu,hr⟩
  obtain ⟨rfl,rfl,rfl⟩ := (route_empty no).mp h
  exact stays hn m _ (Subset.refl _)

end TetrominoDeposition.Ring.Box
