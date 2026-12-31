/-
Le Chen. Unit (iii) AffineTails lower tail: `Reads` measurability on clock cut
fields `X.past` / `X.future` (with `X` from `ltDiagram`) for fixed-`passage`
constant predicates, `innerBad`, and `wScoreR` `<` / `>` events on physical
windows `(a, b]`. Uses the already-built `Ages.ClockEvent` `Reads` lemmas.
-/

module

public import TetrominoDeposition.Speed.AffineTails.LTClock
public import TetrominoDeposition.Speed.AffineTails.FixedInner
public import TetrominoDeposition.Speed.AffineTails.LTStopBasic
public import TetrominoDeposition.Speed.AffineTails.LTShortfall

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal
open TetrominoDeposition.Graphical TetrominoDeposition.Cell
open TetrominoDeposition.Ages

namespace TetrominoDeposition.Speed
namespace AffineTails

set_option linter.unusedSectionVars false

universe v

section ClockReads

variable {α : unitInterval} {hα : 0 < (α : ℝ)} {S : Type v} [MeasurableSpace S] {P : Measure S}
  [IsProbabilityMeasure P] {N : S → Counts} {B : S → Bits}

lemma const_set_reads {X : Diagram S} {Y : S → ClockField} (C : Prop) :
    X.Reads Y {_ω : S | C} := by
  classical
  by_cases hC : C
  · refine ⟨Set.univ, MeasurableSet.univ, ?_⟩
    exact Filter.Eventually.of_forall (fun _ => by simp [hC])
  · refine ⟨∅, MeasurableSet.empty, ?_⟩
    exact Filter.Eventually.of_forall (fun _ => by simp [hC])

lemma reads_iInter_aux {X : Diagram S} {Y : S → ClockField} {ι : Type*} [Countable ι]
    {T : ι → Set S} (h : ∀ i, X.Reads Y (T i)) : X.Reads Y (⋂ i, T i) := by
  have hu := Diagram.reads_iUnion (fun i => (h i).compl)
  have hc := hu.compl
  apply hc.congr
  exact Filter.Eventually.of_forall (fun ω => by simp)

lemma passage_eq_reads_of_slab {X : Diagram S} {Y : S → ClockField} {a b : Time} (hat : a ≤ b)
    {a' p' : ℝ} (hslab : X.slab a' p' = (⟨(a, b), hat⟩ : Window))
    (hs : X.Sees Y a' p') (hk : X.KernelInput) (ha' : 0 ≤ a') (hp' : 0 ≤ p')
    (x y k : ℤ) :
    X.Reads Y {ω | passage (X.N ω) (marks (X.B ω)) a b x y = (↑k : WithBot ℤ)} := by
  have hw := hs.weight hk ha' hp' x y k
  unfold Diagram.slabWeight at hw
  rw [hslab] at hw
  exact hw

lemma passage_const_reads {X : Diagram S} {Y : S → ClockField} {a b : Time} (hat : a ≤ b)
    {a' p' : ℝ} (hslab : X.slab a' p' = (⟨(a, b), hat⟩ : Window))
    (hs : X.Sees Y a' p') (hk : X.KernelInput) (ha' : 0 ≤ a') (hp' : 0 ≤ p')
    (x y q : ℤ) (C : Prop) :
    X.Reads Y {ω | passage (X.N ω) (marks (X.B ω)) a b x y = (↑q : WithBot ℤ) ∧ C} := by
  exact (passage_eq_reads_of_slab hat hslab hs hk ha' hp' x y q).restrict C

lemma wScoreR_lineScore_eq {read : Counts × Marks → ScoreField}
    (hread_eq : ∀ n, good n → exactDepth n → ∀ b, read (n, b) = scores n b)
    (u ν : ℝ) (y : ℤ) {a b : Time} (hab : a ≤ b) {ω : S}
    (hgood : good (N ω)) (he : exactDepth (N ω)) :
    wScoreR P N B read u ν 0 y (wCT a b) ω =
      lineScore (N ω) (marks (B ω)) y (⟨(a, b), hab⟩ : Window) .output u -
        ((b : ℝ) - (a : ℝ)) * velocity P N (marks ∘ B) u := by
  rw [wCT_eq hab, wScoreR_eq_winAffineScore hread_eq u ν 0 y _ ω hgood he]
  simp [winAffineScore]

lemma wScoreR_lt_reads {read : Counts × Marks → ScoreField}
    (hread_eq : ∀ n, good n → exactDepth n → ∀ b, read (n, b) = scores n b)
    (hM : MarkedClocks α P N B) (u ν R : ℝ) (y : ℤ) {a b : Time} (hab : a ≤ b)
    (hk : (ltDiagram α hα P N B hM).KernelInput) {Y : S → ClockField}
    {a' p' : ℝ} (hslab : (ltDiagram α hα P N B hM).slab a' p' = (⟨(a, b), hab⟩ : Window))
    (hs : (ltDiagram α hα P N B hM).Sees Y a' p') (ha' : 0 ≤ a') (hp' : 0 ≤ p') :
    (ltDiagram α hα P N B hM).Reads Y {ω | wScoreR P N B read u ν 0 y (wCT a b) ω < R} := by
  classical
  let X := ltDiagram α hα P N B hM
  have hset_eq : (⋂ x : ℤ, ⋂ q : ℤ,
      ({ω : S | passage (X.N ω) (marks (X.B ω)) a b x y = (↑q : WithBot ℤ)}ᶜ ∪
        {ω : S | (q : ℝ) + u * ((x : ℝ) - (y : ℝ)) - ((b : ℝ) - (a : ℝ)) * velocity P N (marks ∘ B) u < R})) =
      {ω : S | ∀ x q : ℤ, passage (N ω) (marks (X.B ω)) a b x y = (↑q : WithBot ℤ) →
        (q : ℝ) + u * ((x : ℝ) - (y : ℝ)) - ((b : ℝ) - (a : ℝ)) * velocity P N (marks ∘ B) u < R} := by
    ext ω
    constructor
    · intro h x q hp
      have hx : ω ∈ ({ω : S | passage (X.N ω) (marks (X.B ω)) a b x y = (↑q : WithBot ℤ)}ᶜ ∪
          {ω : S | (q : ℝ) + u * ((x : ℝ) - (y : ℝ)) - ((b : ℝ) - (a : ℝ)) * velocity P N (marks ∘ B) u < R}) :=
        Set.mem_iInter.mp (Set.mem_iInter.mp h x) q
      rw [Set.mem_union, Set.mem_compl_iff] at hx
      rcases hx with hna | hrc
      · exact (hna hp).elim
      · exact hrc
    · intro h
      apply Set.mem_iInter.mpr
      intro x
      apply Set.mem_iInter.mpr
      intro q
      rw [Set.mem_union, Set.mem_compl_iff]
      by_cases hp : passage (N ω) (marks (B ω)) a b x y = (↑q : WithBot ℤ)
      · exact Or.inr (h x q hp)
      · exact Or.inl hp
  have hset_reads : X.Reads Y (⋂ x : ℤ, ⋂ q : ℤ,
      ({ω : S | passage (X.N ω) (marks (X.B ω)) a b x y = (↑q : WithBot ℤ)}ᶜ ∪
        {ω : S | (q : ℝ) + u * ((x : ℝ) - (y : ℝ)) - ((b : ℝ) - (a : ℝ)) * velocity P N (marks ∘ B) u < R})) := by
    apply reads_iInter_aux
    intro x
    apply reads_iInter_aux
    intro q
    have h1 : X.Reads Y {ω : S | passage (X.N ω) (marks (X.B ω)) a b x y = (↑q : WithBot ℤ)}ᶜ :=
      (passage_eq_reads_of_slab (X := X) (Y := Y) hab hslab hs hk ha' hp' x y q).compl
    have h2 : X.Reads Y {ω : S | (q : ℝ) + u * ((x : ℝ) - (y : ℝ)) - ((b : ℝ) - (a : ℝ)) * velocity P N (marks ∘ B) u < R} :=
      const_set_reads _
    exact h1.union h2
  rw [hset_eq] at hset_reads
  apply hset_reads.congr
  filter_upwards [search_event (cell_inputs hM).1] with ω hω
  have hws := wScoreR_lineScore_eq (P := P) (N := N) (B := B) hread_eq u ν y hab (ω := ω) hω.1 hω.2
  apply Iff.intro
  · intro hmem
    change wScoreR P N B read u ν 0 y (wCT a b) ω < R at hmem
    rw [hws] at hmem
    change ∀ x q : ℤ, passage (N ω) (marks (B ω)) a b x y = (↑q : WithBot ℤ) →
      (q : ℝ) + u * ((x : ℝ) - (y : ℝ)) - ((b : ℝ) - (a : ℝ)) * velocity P N (marks ∘ B) u < R
    intro x q hp
    have hle := pay_mem_lineScore_le (u := u) (w := (⟨(a, b), hab⟩ : Window)) hω.1 hω.2 hp
    linarith
  · intro hmem
    change ∀ x q : ℤ, passage (N ω) (marks (B ω)) a b x y = (↑q : WithBot ℤ) →
      (q : ℝ) + u * ((x : ℝ) - (y : ℝ)) - ((b : ℝ) - (a : ℝ)) * velocity P N (marks ∘ B) u < R at hmem
    rw [hws]
    obtain ⟨x, q, hp, hq⟩ := max_witness_passage (w := (⟨(a, b), hab⟩ : Window)) (u := u) hω.1 hω.2
    have h1 := hmem x q hp
    linarith

lemma wScoreR_gt_reads {read : Counts × Marks → ScoreField}
    (hread_eq : ∀ n, good n → exactDepth n → ∀ b, read (n, b) = scores n b)
    (hM : MarkedClocks α P N B) (u ν R : ℝ) (y : ℤ) {a b : Time} (hab : a ≤ b)
    (hk : (ltDiagram α hα P N B hM).KernelInput) {Y : S → ClockField}
    {a' p' : ℝ} (hslab : (ltDiagram α hα P N B hM).slab a' p' = (⟨(a, b), hab⟩ : Window))
    (hs : (ltDiagram α hα P N B hM).Sees Y a' p') (ha' : 0 ≤ a') (hp' : 0 ≤ p') :
    (ltDiagram α hα P N B hM).Reads Y {ω | R < wScoreR P N B read u ν 0 y (wCT a b) ω} := by
  classical
  let X := ltDiagram α hα P N B hM
  have hset_reads : X.Reads Y
      {ω : S | ∃ x q : ℤ, passage (X.N ω) (marks (X.B ω)) a b x y = (↑q : WithBot ℤ) ∧
        R < (q : ℝ) + u * ((x : ℝ) - (y : ℝ)) - ((b : ℝ) - (a : ℝ)) * velocity P N (marks ∘ B) u} := by
    apply Diagram.reads_exists
    intro x
    apply Diagram.reads_exists
    intro q
    exact passage_const_reads (X := X) (Y := Y) hab hslab hs hk ha' hp' x y q _
  apply hset_reads.congr
  filter_upwards [search_event (cell_inputs hM).1] with ω hω
  have hws := wScoreR_lineScore_eq (P := P) (N := N) (B := B) hread_eq u ν y hab (ω := ω) hω.1 hω.2
  apply Iff.intro
  · intro hmem
    change R < wScoreR P N B read u ν 0 y (wCT a b) ω at hmem
    rw [hws] at hmem
    change ∃ x q : ℤ, passage (N ω) (marks (B ω)) a b x y = (↑q : WithBot ℤ) ∧
      R < (q : ℝ) + u * ((x : ℝ) - (y : ℝ)) - ((b : ℝ) - (a : ℝ)) * velocity P N (marks ∘ B) u
    obtain ⟨x, q, hp, hq⟩ := max_witness_passage (w := (⟨(a, b), hab⟩ : Window)) (u := u) hω.1 hω.2
    exact ⟨x, q, hp, by linarith⟩
  · intro hmem
    change ∃ x q : ℤ, passage (N ω) (marks (B ω)) a b x y = (↑q : WithBot ℤ) ∧
      R < (q : ℝ) + u * ((x : ℝ) - (y : ℝ)) - ((b : ℝ) - (a : ℝ)) * velocity P N (marks ∘ B) u at hmem
    rw [hws]
    obtain ⟨x, q, hp, hrc⟩ := hmem
    have hle := pay_mem_lineScore_le (u := u) (w := (⟨(a, b), hab⟩ : Window)) hω.1 hω.2 hp
    linarith

end ClockReads

end AffineTails
end TetrominoDeposition.Speed
