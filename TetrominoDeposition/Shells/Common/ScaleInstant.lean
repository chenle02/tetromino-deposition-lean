/-
Le Chen. A bound at coincident time coordinates. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Common.Target
public import TetrominoDeposition.Shells.Diameter.SpliceStay

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Shells.Common

open Cell (AxisZ)
open Variables (Scales Shape)

private lemma scale_decision (d : Decision) (hd : d.Allowed) : d.reward ≤ 1 := by
  obtain ⟨t,z,i⟩ := d
  cases z with
  | none => exact zero_le_one
  | some j =>
    change Graphical.weight (Cell.cell j.2) 0 i ≤ 1
    rw [(Cell.cell_data j.2).2.2 i hd]
    split <;> simp

/-- A segment of zero duration may earn one stay. Every decision would
end at the same layer, so the strict order rules out a second one. -/
lemma scale_instant {X : AxisZ} {p : History} (hp : p.Valid X none)
    (he : time p.first = time p.last) (v : ℝ) : p.centered v ≤ 1 := by
  have hpost (d : Decision) (hd : d ∈ p.steps) : d.post = after (time p.first) := by
    obtain ⟨_,hb,c,hc,hr⟩ := hp.2.2.2.2.1 d hd
    obtain ⟨t,e,_,rfl,ha,_⟩ := Diameter.splice_required.mp hr
    rw [ha] at hb ⊢
    have ht : t = time p.first := le_antisymm
      ((show t ≤ time p.last from Prod.Lex.monotone_fst _ _ hb).trans_eq he.symm)
      (Prod.Lex.monotone_fst _ _ hc)
    rw [ht]
  have hu : p.reward ≤ 1 := by
    cases hd : p.steps with
    | nil => simp [History.reward,hd]
    | cons d ds =>
      have hm : d ∈ p.steps := by rw [hd]; exact List.mem_cons_self
      cases ds with
      | nil =>
        simpa only [History.reward,hd,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
          add_zero] using scale_decision d (hp.2.2.2.2.1 d hm).1
      | cons e es =>
        have hn : e ∈ p.steps := by rw [hd]; exact List.mem_cons_of_mem _ List.mem_cons_self
        have hpair := hp.2.2.2.1
        rw [hd,List.pairwise_cons] at hpair
        have hlt := hpair.1 e List.mem_cons_self
        exact (hlt.ne ((hpost d hm).trans (hpost e hn).symm)).elim
  rw [History.centered,History.duration,he,sub_self,mul_zero,sub_zero]
  exact_mod_cast hu

end TetrominoDeposition.Shells.Common
