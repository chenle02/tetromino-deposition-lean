/-
Le Chen. Peel the first action using the post-layer cut, also for stays and shifts.
Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.LineInput.Choices

@[expose] public section
noncomputable section

open Set Function

namespace TetrominoDeposition.Shells.LineInput

open Graphical

open CuttingPlanarity
variable {n m : Counts} {k l : Cell.Bits} {X : Cell.AxisZ} {o : ZeroOption} {i : ℤ}
  {a b : Layer} {d : Decision}
variable {ds : List Decision}

def paths (X : Cell.AxisZ) (o : ZeroOption) (a b : Layer) (i : ℤ) : Set (List Decision) :=
  {l | (History.mk a b i l).Valid X o}

lemma head_mem (hp : d :: ds ∈ paths X o a b i) : d ∈ candidates X o a b i := by
  change (History.mk a b i (d :: ds)).Valid X o at hp
  obtain ⟨ha,hb,x,hx,hr⟩ := hp.2.2.2.2.1 d List.mem_cons_self
  have lt := (required_gap hr).2.2.1
  have hs : (History.mk a b i (d :: ds)).site x = i := by
    simp [History.site,History.word,lt.not_ge,Cell.tracedSites]
  rw [hs] at hr
  exact ⟨ha,hb,x,hx,hr⟩

lemma tail_mem (hp : d :: ds ∈ paths X o a b i) :
    ds ∈ paths X o d.post b (i+d.move) := by
  let p := History.mk a b i (d :: ds)
  change p.Valid X o at hp
  have hd : d ∈ p.steps := List.mem_cons_self
  have hb := step_bounds hp hd
  have hl : IsLayer o d.post := step_layer hp hd
  have hv := ((cutting X).1 p o hp d.post b hl hp.2.1 ⟨hb.1.le,hb.2,le_rfl⟩).1.1
  have ho : ∀ e ∈ ds, d.post < e.post := (List.pairwise_cons.mp hp.2.2.2.1).1
  have hs : p.site d.post = i+d.move := by
    have he : past ds d.post = [] :=
      List.filter_eq_nil_iff.mpr fun e hm => by simp [(ho e hm).not_ge]
    rw [site_delta hp.2.2.2.1]
    unfold past at he
    simp [p,past,he,CuttingPlanarity.delta]
  have ht : ds.filter (fun e => decide (d.post < e.post ∧ e.post ≤ b)) = ds := by
    refine List.filter_eq_self.mpr ?_
    intro e hm
    exact decide_eq_true ⟨ho e hm,(step_bounds hp (show e ∈ p.steps from List.mem_cons_of_mem _ hm)).2⟩
  have eq : p.restrict d.post b = History.mk d.post b (i+d.move) ds := by
    rw [History.restrict,hs]
    simp [p]
    exact fun e hm => of_decide_eq_true (List.filter_eq_self.mp ht e hm)
  rw [eq] at hv
  exact hv

end TetrominoDeposition.Shells.LineInput
