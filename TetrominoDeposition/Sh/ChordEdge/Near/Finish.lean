/- Le Chen. P:sh-chord B3. Book, Chapter 20. The tilted mean estimate implies both square bounds
at every output. -/
module

public import TetrominoDeposition.Sh.ChordEdge.Near.FinishBounds
public import TetrominoDeposition.Sh.ChordEdge.Near.FinishScores

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
namespace TetrominoDeposition.Sh.ChordEdge.Near

open Graphical

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {μ : Measure Mark} [IsProbabilityMeasure μ] {N : Ω → Counts} {B : Ω → Marks}

lemma finish_at (hμ : 0 < chordClock μ) (hc : Inputs μ P N B) {v M r ε α : ℝ}
    (hr : 0 < r) (hM : 0 < M) (hα : α ≤ ε) (ha : α ≤ ε^2/16) (hlarge : 96 ≤ ε^2*r)
    (hflat : (∫ ω, chordScore μ N B r 0 0 ω ∂P) ≤ r*v)
    (htilt : r*v + M - (∫ ω, chordScore μ N B r (M/r) 0 ω ∂P) ≤ α*M) :
    NearAt μ P N B v M r ε (tilted (chordTime μ r) (M/r)) := by
  let t := chordTime μ r
  let u := M/r
  have hu : 0 < u := div_pos hM hr
  have hur : u*r = M := div_mul_cancel₀ M hr.ne'
  refine ⟨measurable_tilted _ _,fun y => ?_⟩
  let Z := readChoice (tilted t u) t y N B
  let D := fun ω => ((Z ω).1 : ℝ)
  let Q := fun ω => ((Z ω).2 : ℝ)
  let R := fun ω => (chordRight (N ω) (B ω) t y : ℝ)
  let L := fun ω => (chordLeft (N ω) (B ω) t y : ℝ)
  let F := chordScore μ N B r 0 y
  let G := chordScore μ N B r u y
  have hw : ∀ᵐ ω ∂P, Cell.passage (N ω) (B ω) 0 t (y + (Z ω).1) y = ↑(Z ω).2 ∧
      Q ω + u*D ω = G ω := by
    filter_upwards [Cell.search_event hc.1] with ω hω
    exact tilted_spec hω.1 hω.2 (B ω) t u y
  have hcmp : ∀ᵐ ω ∂P, Q ω ≤ F ω ∧ D ω ≤ R ω ∧ |D ω| ≤ R ω + L ω ∧
      F ω - u*L ω ≤ G ω := by
    filter_upwards [hw,Cell.search_event hc.1] with ω hω hn
    obtain ⟨hq,hg⟩ := compare_winners hn.1 hn.2 hu.le hω.1
    obtain ⟨hl,hd⟩ := reached_offset hn.1 hω.1
    have hl' : -L ω ≤ D ω := hl
    have hd' : D ω ≤ R ω := hd
    have hp : 0 ≤ R ω := Nat.cast_nonneg _
    have hp' : 0 ≤ L ω := Nat.cast_nonneg _
    exact ⟨hq,hd,abs_le.mpr ⟨by linarith only [hl',hp],by linarith only [hd',hp']⟩,hg⟩
  obtain ⟨mR,eR,vR,_⟩ := Reach.reach_bounds hμ hc hr y (R := chordRight) (by simp)
  obtain ⟨mL,eL,vL,_⟩ := Reach.reach_bounds hμ hc hr y (R := chordLeft) (by simp)
  have iF : Integrable F P := (Cell.lineScore_mean hc y (Cell.initialWindow t) .output 0).1
  have iG : Integrable G P := (Cell.lineScore_mean hc y (Cell.initialWindow t) .output u).1
  have eF : (∫ ω, F ω ∂P) ≤ r*v := (score_mean_shift hc r 0 y).trans_le hflat
  have eG : r*v + M - (∫ ω, G ω ∂P) ≤ α*M := by
    unfold G
    rw [score_mean_shift hc r u y]
    exact htilt
  obtain ⟨iQ,iD,hdef,iH,hH⟩ := winner_means (Q := Q) (D := D) (R := R) (L := L)
    hu hur iF iG (mR.integrable one_le_two) (mL.integrable one_le_two)
    (measurable_displacement hc t u y) eR eF eG (by
      filter_upwards [hw,hcmp] with ω hp h
      exact ⟨hp.2,h.1,h.2.1,h.2.2.1⟩)
  let J := fun ω => envelope u M r (F ω + u*R ω - G ω) (R ω) (L ω)
  have hj : Integrable J P ∧ (∫ ω, J ω ∂P) ≤ (ε*M)^2 :=
    envelope_mean hr.le hM.le hur ha hlarge iH hH (reach_square mR eR vR) (reach_square mL eL vL)
  have he : ∀ᵐ ω ∂P, (F ω - Q ω)^2 ≤ J ω ∧ u^2*(D ω-r)^2 ≤ J ω := by
    filter_upwards [hw,hcmp] with ω hp h
    exact envelope_bounds hu hM.le hur h.1 h.2.1 hp.2 h.2.2.2
  have hf := square_of_envelope (X := fun ω => F ω - Q ω) (r := M)
    hj.1 hj.2 (iF.sub iQ).aestronglyMeasurable zero_lt_one (one_mul M)
    (he.mono fun _ h => by rw [one_pow,one_mul]; exact h.1)
  have hd := square_of_envelope (X := fun ω => D ω - r)
    hj.1 hj.2 (iD.sub (integrable_const r)).aestronglyMeasurable hu hur
    (he.mono fun _ h => h.2)
  exact ⟨hw,iQ,iD,hf.1,hd.1,⟨hdef.1,hdef.2.trans (mul_le_mul_of_nonneg_right hα hM.le)⟩,
    hf.2,hd.2⟩

theorem finish (hμ : 0 < chordClock μ) (hc : Inputs μ P N B) {v : ℝ}
    (hs : Sizes μ P N B v)
    (hme : ∀ ε : ℝ, 0 < ε → ∀ᶠ r : ℝ in atTop, ∀ T : ℝ, r ≤ T →
      let M := scale μ P N B v T r
      r*v + M - (∫ ω, chordScore μ N B r (M/r) 0 ω ∂P) ≤ ε*M) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ r : ℝ in atTop, ∀ T : ℝ, r ≤ T →
      let M := scale μ P N B v T r
      NearAt μ P N B v M r ε (tilted (chordTime μ r) (M/r)) := by
  intro ε hε
  let α := min ε (ε^2/16)
  have ha : 0 < α := lt_min hε (by positivity)
  filter_upwards [hme α ha,eventually_ge_atTop (1:ℝ),eventually_ge_atTop (96/ε^2)]
    with r hm hr he T hT
  obtain ⟨_,_,hM,_,_,hf⟩ := (hs T (hr.trans hT)).2 r ⟨hr,hT⟩
  exact finish_at hμ hc (α := α) (zero_lt_one.trans_le hr) (zero_lt_one.trans_le hM)
    (min_le_left _ _) (min_le_right _ _) ((div_le_iff₀' (sq_pos_of_pos hε)).mp he)
    (sub_nonneg.mp hf.1) (hm T hT)

end TetrominoDeposition.Sh.ChordEdge.Near
