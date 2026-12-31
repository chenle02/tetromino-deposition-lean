/-
Le Chen. Sites and a farthest visit on a finite layered history. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Variables.PathMatch

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells.Variables

open Cell (AxisZ)
variable {X : AxisZ} {o : ZeroOption} {p : History} {a b c : Layer}

lemma on_first (hp : p.Valid X o) : p.On o p.first :=
  ⟨hp.1, le_rfl, hp.2.2.1⟩

lemma on_last (hp : p.Valid X o) : p.On o p.last :=
  ⟨hp.2.1,hp.2.2.1,le_rfl⟩

lemma after_first (hp : p.Valid X o) {d : Decision} (hd : d ∈ p.steps) :
    p.first < d.post := by
  obtain ⟨_,_,a,h,hr⟩ := hp.2.2.2.2.1 d hd
  exact h.trans_lt (required_layers hr).1

lemma at_first (hp : p.Valid X o) : p.site p.first = p.start := by
  have he : p.steps.takeWhile (fun d => decide (d.post ≤ p.first)) = [] := by
    cases hl : p.steps with
    | nil => rfl
    | cons d ds =>
      have hd : d ∈ p.steps := by rw [hl]; simp
      simp [List.takeWhile, (after_first hp hd).not_ge]
  unfold History.site
  rw [he]
  cases p.word <;> rfl

lemma site_finite (p : History) : (Set.range p.site).Finite := by
  have h := (Set.finite_Iic p.steps.length).image (Cell.tracedSites p.word p.start)
  refine h.subset ?_
  rintro i ⟨a,rfl⟩
  exact ⟨_,(List.takeWhile_prefix _).length_le,rfl⟩

lemma farthest (hp : p.Valid X o) :
    ∃ a, p.On o a ∧ Box p o |(p.site a : ℝ)| := by
  let J := p.site '' {a | p.On o a}
  have hf : J.Finite := (site_finite p).subset (Set.image_subset_range _ _)
  have hn : J.Nonempty := ⟨_,p.first,on_first hp,rfl⟩
  obtain ⟨i,⟨a,ha,rfl⟩,h⟩ := Set.Finite.exists_maximalFor (fun i : ℤ => |(i:ℝ)|) J hf hn
  refine ⟨a,ha,fun c hc => ?_⟩
  exact le_of_not_gt fun hlt => (not_le.mpr hlt) (h ⟨c,hc,rfl⟩ hlt.le)

lemma box_first {w : ℝ} (hp : p.Valid X o) (hb : Box p o w) : nearSite w p.start := by
  rw [← at_first hp]
  exact hb _ (on_first hp)

lemma box_finish {w : ℝ} (hp : p.Valid X o) (hb : Box p o w) : nearSite w p.finish :=
  hb _ (on_last hp)

lemma cut_valid (hc : Cutting X) (hp : p.Valid X o)
    (ha : p.On o a) (hb : p.On o b) (hab : a ≤ b) :
    (p.restrict a b).Valid X o :=
  (hc.1 p o hp a b ha.1 hb.1 ⟨ha.2.1,hab,hb.2.2⟩).1.1

lemma cut_site (hc : Cutting X) (hp : p.Valid X o)
    (ha : p.On o a) (hb : p.On o b) (h : c ∈ Icc a b) :
    (p.restrict a b).site c = p.site c :=
  (hc.1 p o hp a b ha.1 hb.1 ⟨ha.2.1,h.1.trans h.2,hb.2.2⟩).2 c h

lemma cut_box {w : ℝ} (hc : Cutting X) (hp : p.Valid X o)
    (ha : p.On o a) (hb : p.On o b) (hw : Box p o w) : Box (p.restrict a b) o w := by
  intro c h
  have h' : c ∈ Icc a b := h.2
  rw [cut_site hc hp ha hb h']
  exact hw c ⟨h.1,ha.2.1.trans h'.1,h'.2.trans hb.2.2⟩

end TetrominoDeposition.Shells.Variables
