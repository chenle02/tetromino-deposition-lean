/-
Le Chen. Extend a confined return inside an interval to the chosen endpoint faces. Book,
Chapter 17.
-/
module

public import TetrominoDeposition.Ring.ConditionalLocal.Target
public import TetrominoDeposition.Ring.DyadicBox.Extend

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Ring.Returns

open Graphical Confined Box

/-- A return over the ordinary time window (a,b]. -/
def home (n : Counts) (m : Cell.Bits) (x : ℤ) (J : Set ℤ) (v : ℝ) (a b : Time)
    (E : ℝ) : Prop :=
  joins {x} J (v * ((b:ℝ) - a) - E) (traceLine n m a (Ioc a b))

variable {n : Counts} {m : Cell.Bits} {x : ℤ} {J V : Set ℤ} {a b c d : Time}
  {w : Set Time} {q : ℤ} {h v E : ℝ}

private lemma stay_at (hn : regular n) (m : Cell.Bits) (a : Time) (w : Set Time) (x : ℤ) :
    ∃ p, 0 ≤ p ∧ traceLine n m a (w ∩ {a}) x x p {x} := by
  by_cases launch : a ∈ w ∧ ring n x a
  · have last := last_at m (show a ∈ w ∩ {a} from ⟨launch.1,rfl⟩)
      (fun _ hz => (mem_singleton_iff.mp hz.2).le) launch.2
    have no : ∀ u ∈ Ioo a a, ¬ring n x u := fun _ hz => (hz.1.not_ge hz.2.le).elim
    have tail : traceLine n m a (Ioo a a) x x 0 {x} :=
      (route_empty no).mpr ⟨rfl,rfl,rfl⟩
    exact ⟨0+1,by decide,stay_step hn last tail⟩
  have no : ∀ u ∈ w ∩ {a}, ¬ring n x u := by
    rintro u ⟨hu,he⟩ hr
    obtain rfl := mem_singleton_iff.mp he
    exact launch ⟨hu,hr⟩
  exact ⟨0,le_rfl,(route_empty no).mpr ⟨rfl,rfl,rfl⟩⟩

private lemma add_face (hn : regular n) (hV : V ⊆ J) (hq : h ≤ (q : ℝ))
    (ht : traceLine n m a (w ∩ Ioi a) x x q V) :
    joins {x} J h (segment n m a w) := by
  obtain ⟨p,hp,hb⟩ := stay_at hn m a w x
  intro i hi j hj
  rw [mem_singleton_iff] at hi hj
  subst i j
  have hqp : q ≤ q + p := le_add_of_nonneg_right hp
  exact ⟨q+p,V,hV,hq.trans (Int.cast_le.mpr hqp),x,q,p,V,{x},ht,hb,rfl,
    (union_eq_self_of_subset_right (singleton_subset_iff.mpr ht.mem)).symm⟩

lemma line_stay (hn : regular n) (m : Cell.Bits) (hx : x ∈ J) (ho : w ⊆ Icc a b)
    (hh : h ≤ 0) : joins {x} J h (segment n m a w) := by
  obtain ⟨p,hp,ht⟩ := stays hn m x (show w ∩ Ioi a ⊆ Ioc a b from
    fun _ hz => ⟨hz.2,(ho hz.1).2⟩)
  exact add_face hn (singleton_subset_iff.mpr hx) (hh.trans (by exact_mod_cast hp)) ht

/-- The ordinary return ends strictly before b. Stays therefore suffice no
matter which face of b is selected, and the lower face is handled separately. -/
lemma line_fill (hn : regular n) (hac : a ≤ c) (hcd : c ≤ d) (hdb : d < b)
    (hi : Ioo a b ⊆ w) (ho : w ⊆ Icc a b)
    (keep : ∀ q : ℤ, v * ((d:ℝ) - c) - E ≤ q → h ≤ q)
    (hc : home n m x J v c d E) :
    joins {x} J h (segment n m a w) := by
  obtain ⟨r,V,hV,hr,path⟩ := hc x rfl x rfl
  obtain ⟨p,hp,early⟩ := extend_segment hn hac hcd le_rfl Ioo_subset_Ioc_self
    Ioc_subset_Icc_self (fun hz => (hz.1.ne rfl).elim)
    ((segment_ordinary _ _ _ _ _ _ _ _).mpr path)
  obtain ⟨l,hl,late⟩ := stays hn m x (show w ∩ Ioi d ⊆ Ioc d b from
    fun _ hz => ⟨hz.2,(ho hz.1).2⟩)
  have full := trace_join (hac.trans hcd) (show w ∩ Ioi d ⊆ Ioi d from fun _ hz => hz.2)
    late early
  have eq : Ioc a d ∪ (w ∩ Ioi d) = w ∩ Ioi a := by
    ext z
    constructor
    · rintro (hz | hz)
      · exact ⟨hi ⟨hz.1,hz.2.trans_lt hdb⟩,hz.1⟩
      · exact ⟨hz.1,(hac.trans hcd).trans_lt hz.2⟩
    · intro hz
      rcases le_or_gt z d with hzd|hzd
      · exact Or.inl ⟨hz.2,hzd⟩
      · exact Or.inr ⟨hz.1,hzd⟩
  rw [eq,singleton_union,insert_eq_of_mem early.mem] at full
  exact add_face hn hV ((keep r hr).trans (Int.cast_le.mpr (hp.trans
    (le_add_of_nonneg_right hl)))) full

end TetrominoDeposition.Ring.Returns
