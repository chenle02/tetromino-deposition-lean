/-
Le Chen. An ordinary connection of cost at most speed times duration, for any two ordered
layers. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Variables.SiteClocks

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells.Variables

open Cell (AxisZ)
open scoped Classical

lemma traced_stays (L : List Decision) (h : ∀ d ∈ L, d.move = 0) (x : ℤ) (k : ℕ) :
    Cell.tracedSites (L.map Decision.move) x k = x := by
  induction L generalizing k with
  | nil => rfl
  | cons d ds ih =>
    cases k with
    | zero => rfl
    | succ k =>
      rw [List.map_cons,Cell.tracedSites,h _ (by simp),add_zero]
      exact ih (fun e he => h _ (by simp [he])) _

lemma stay_allowed (a : Layer) (i : ℤ) (e : Bool) :
    Decision.Allowed ⟨a,some (i,e),0⟩ := by
  change (0:ℤ) ∈ Graphical.readers (Cell.cell e)
  rw [(Cell.cell_data _).2.1]
  cases e <;> simp

variable {X : AxisZ} {a b : Layer}

theorem stay (hx : RegularAxis X) (ha : IsLayer none a) (hb : IsLayer none b)
    (hab : a ≤ b) (i : ℤ) (v : ℝ) :
    ∃ p, Endpoints X none a b i i p ∧ p.cost v ≤ v * (time b - time a) := by
  let J := (atSite_finite hx a b i).toFinset
  let f := fun t => Decision.mk (after t) (some (i,markAt X i t)) 0
  let p := History.mk a b i (J.sort.map f)
  have h0 : ∀ c, p.site c = i := by
    intro c
    refine traced_stays _ ?_ _ _
    intro d hd
    obtain ⟨t,_,rfl⟩ := List.mem_map.mp hd
    rfl
  have hm (t : ℝ) : t ∈ J.sort ↔ t ∈ atSite X a b i := by simp [J]
  have hv : p.Valid X none := by
    refine ⟨ha,hb,hab,?_,?_,?_⟩
    · apply List.pairwise_map.mpr
      have ht : J.sort.Pairwise (· < ·) := J.sortedLT_sort.pairwise
      exact ht.imp (fun {_ _} h => earlier h)
    · intro d hd
      obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hd
      obtain ⟨hl,hu,he⟩ := (hm t).mp ht
      refine ⟨stay_allowed _ _ _,hu,before t,hl,?_⟩
      rw [h0]
      exact .inl ⟨t,markAt X i t,Classical.epsilon_spec he,rfl,rfl,rfl⟩
    · intro c d z hc hd hr
      rw [h0] at hr
      rcases hr with ⟨t,e,he,rfl,rfl,rfl⟩|⟨_,h,_⟩|⟨_,h,_⟩
      · have heq : markAt X i t = e :=
          launch_unique hx (Classical.epsilon_spec (show ∃ e, Launch X t (i,e) from ⟨_,he⟩)) he
        exact ⟨f t,List.mem_map.mpr ⟨t,(hm t).mpr ⟨hc,hd,e,he⟩,rfl⟩,rfl,
          congrArg (fun e => some (i,e)) heq⟩
      · cases h
      · cases h
  have hn : 0 ≤ p.reward := (list_bound (L := p.steps)
    (fun d hd => (hv.2.2.2.2.1 d hd).1) i 0).2.1
  exact ⟨p,⟨⟨hv,rfl,rfl⟩,rfl,h0 _⟩,
    sub_le_self (v * p.duration) (show (0:ℝ) ≤ p.reward by exact_mod_cast hn)⟩

end TetrominoDeposition.Shells.Variables
