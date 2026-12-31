/-
Le Chen. Endpoint conventions, restrictions and additive costs on a regular axis. Book,
Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Variables.PathSites

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells.Variables

open Cell (AxisZ)
variable {X : AxisZ} {o : ZeroOption} {p q : History} {a b c d : Layer} {x y z : ℤ}

lemma cut_endpoints (hc : Cutting X) (hp : p.Valid X o)
    (ha : p.On o a) (hb : p.On o b) (hab : a ≤ b) :
    Endpoints X o a b (p.site a) (p.site b) (p.restrict a b) :=
  ⟨⟨cut_valid hc hp ha hb hab,rfl,rfl⟩,rfl,cut_site hc hp ha hb ⟨hab,le_rfl⟩⟩

lemma cost_join (v : ℝ) (h : p.last = q.first) :
    (p.join q).cost v = p.cost v + q.cost v := by
  simp only [History.cost,History.duration,History.reward,History.join,List.map_append,
    List.sum_append,Int.cast_add,h]
  ring

lemma cost_split (hc : Cutting X) (hp : p.Valid X o) (ha : p.On o a) (v : ℝ) :
    p.cost v = (p.restrict p.first a).cost v + (p.restrict a p.last).cost v :=
  (congrArg (fun q : History => q.cost v) (hc.2.1 p o hp a ha)).symm.trans (cost_join v rfl)

lemma cut_cut (hc : Cutting X) (hp : p.Valid X o)
    (ha : p.On o a) (hb : p.On o b) (hac : a ≤ c) (hcd : c ≤ d) (hdb : d ≤ b) :
    (p.restrict a b).restrict c d = p.restrict c d := by
  have hs := cut_site hc hp ha hb (show c ∈ Icc a b from ⟨hac,hcd.trans hdb⟩)
  have he (z : Decision) :
      (decide (c < z.post ∧ z.post ≤ d) && decide (a < z.post ∧ z.post ≤ b)) =
        decide (c < z.post ∧ z.post ≤ d) := by
    by_cases hz : c < z.post ∧ z.post ≤ d
    · simp [hz, hac.trans_lt hz.1, hz.2.trans hdb]
    · simp [hz]
  unfold History.restrict at hs ⊢
  simp only [hs,List.filter_filter,he]

lemma cut_cost (hc : Cutting X) (hp : p.Valid X o)
    (ha : p.On o a) (hb : p.On o b) (hc' : p.On o c)
    (hab : a ≤ b) (hbc : b ≤ c) (v : ℝ) :
    (p.restrict a c).cost v = (p.restrict a b).cost v + (p.restrict b c).cost v := by
  have hv := cut_valid hc hp ha hc' (hab.trans hbc)
  have h : (p.restrict a c).On o b := ⟨hb.1,hab,hbc⟩
  rw [cost_split hc hv h v]
  change ((p.restrict a c).restrict a b).cost v + ((p.restrict a c).restrict b c).cost v = _
  rw [cut_cut hc hp ha hc' le_rfl hab hbc,cut_cut hc hp ha hc' hab hbc le_rfl]

lemma join_endpoints (hc : Cutting X)
    (hp : Endpoints X o a b x y p) (hq : Endpoints X o b c y z q) :
    Endpoints X o a c x z (p.join q) := by
  rcases hp with ⟨⟨hp,rfl,rfl⟩,rfl,rfl⟩
  rcases hq with ⟨⟨hq,hb,rfl⟩,h,rfl⟩
  obtain ⟨hjoin,_,_,he⟩ := hc.2.2 p q o hp hq hb.symm h.symm
  have h1 : (p.join q).On o q.first :=
    ⟨hq.1,hp.2.2.1.trans hb.ge,hq.2.2.1⟩
  have h2 := on_last hjoin.1
  have hs := cut_site hc hjoin.1 h1 h2 (show q.last ∈ Icc q.first q.last from
    ⟨hq.2.2.1,le_rfl⟩)
  change ((p.join q).restrict q.first q.last).site q.last = _ at hs
  rw [he] at hs
  exact ⟨hjoin,rfl,hs.symm⟩

end TetrominoDeposition.Shells.Variables
