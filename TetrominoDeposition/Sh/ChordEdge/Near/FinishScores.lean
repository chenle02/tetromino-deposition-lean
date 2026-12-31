/- Le Chen. P:sh-chord B3. Flat and tilted winners, at a common
output, and the mean inequalities for their scores. -/
module

public import TetrominoDeposition.Sh.ChordEdge.NearTarget
public import TetrominoDeposition.Sh.ChordEdge.Near.Selector
public import TetrominoDeposition.Sh.ReachTail
public import TetrominoDeposition.Cell.ExpectedScore
public import TetrominoDeposition.Cell.BlockFields

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
namespace TetrominoDeposition.Sh.ChordEdge.Near

open Graphical Cell

lemma reached_offset {n : Counts} {b : Marks} {t : Time} {y i q : ℤ} (hn : good n)
    (hp : passage n b 0 t (y+i) y = ↑q) :
    -(chordLeft n b t y : ℝ) ≤ i ∧ (i : ℝ) ≤ chordRight n b t y := by
  have h : y+i ∈ chordReach n b t y := by
    change passage n b 0 t (y+i) y ≠ ⊥
    rw [hp]
    exact WithBot.coe_ne_bot
  rw [Reach.reach_interval hn,mem_Icc] at h
  rw [Reach.left_eq hn,Reach.right_eq hn]
  exact_mod_cast (show -(Reach.out false n b 0 t y : ℤ) ≤ i ∧
    i ≤ (Reach.out true n b 0 t y : ℤ) from by omega)

/-- A tilted winner gives an ordinary reward at most the flat score.
The flat winner gives an admissible offer at the new tilt. -/
lemma compare_winners {n : Counts} {b : Marks} {t : Time} {y i q : ℤ} (hn : good n)
    (hd : exactDepth n) {u : ℝ} (hu : 0 ≤ u) (hp : passage n b 0 t (y+i) y = ↑q) :
    (q : ℝ) ≤ lineScore n b y (initialWindow t) .output 0 ∧
    lineScore n b y (initialWindow t) .output 0 - u * chordLeft n b t y ≤
      lineScore n b y (initialWindow t) .output u := by
  have h := score_is_max (b := b) (z := y) (w := initialWindow t) (side := .output)
    (u := 0) hn hd
  have hi : (i,q) ∈ choices n b y (initialWindow t) .output := hp
  refine ⟨by simpa [pay] using h.2 (mem_image_of_mem _ hi),?_⟩
  obtain ⟨⟨j,k⟩,hj,he⟩ := h.1
  have hlo := (reached_offset (i := j) (q := k) (y := y) (b := b) (t := t) hn hj).1
  have h' := (score_is_max (u := u) hn hd).2 (mem_image_of_mem _ hj)
  simp [pay,EndFixed.start,EndFixed.finish] at he h'
  linarith only [he,h',mul_le_mul_of_nonneg_left hlo hu]

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {u M r v α : ℝ} {F G Q D R L : Ω → ℝ}

/-- Integrability and both first-moment estimates, before taking squares. -/
lemma winner_means (hu : 0 < u) (hur : u*r = M)
    (iF : Integrable F P) (iG : Integrable G P) (iR : Integrable R P) (iL : Integrable L P)
    (mD : AEStronglyMeasurable D P) (hR : (∫ ω, R ω ∂P) = r)
    (hF : (∫ ω, F ω ∂P) ≤ r*v) (hG : r*v + M - (∫ ω, G ω ∂P) ≤ α*M)
    (h : ∀ᵐ ω ∂P, Q ω + u*D ω = G ω ∧ Q ω ≤ F ω ∧ D ω ≤ R ω ∧ |D ω| ≤ R ω + L ω) :
    Integrable Q P ∧ Integrable D P ∧
    r*v - (∫ ω, Q ω ∂P) ∈ Icc 0 (α*M) ∧
    Integrable (fun ω => F ω + u*R ω - G ω) P ∧
    (∫ ω, F ω + u*R ω - G ω ∂P) ≤ α*M := by
  have iD : Integrable D P := (iR.add iL).mono' mD (h.mono fun ω hw => by
    rw [Real.norm_eq_abs]; exact hw.2.2.2)
  have iQ : Integrable Q P := (iG.sub (iD.const_mul u)).congr (h.mono fun ω hw => by
    change G ω - u*D ω = Q ω
    rw [← hw.1,add_sub_cancel_right])
  have hd := (integral_mono_ae iD iR (h.mono fun _ hw => hw.2.2.1)).trans_eq hR
  have hq := (integral_mono_ae iQ iF (h.mono fun _ hw => hw.2.1)).trans hF
  refine ⟨iQ,iD,⟨sub_nonneg.mpr hq,?_⟩,(iF.add (iR.const_mul u)).sub iG,?_⟩
  · have he : (∫ ω, Q ω + u*D ω ∂P) = ∫ ω, G ω ∂P :=
      integral_congr_ae (h.mono fun _ hw => hw.1)
    rw [integral_add iQ (iD.const_mul u),integral_const_mul] at he
    linarith only [mul_le_mul_of_nonneg_left hd hu.le,hur,he,hG]
  · have i : Integrable (fun ω => F ω + u*R ω) P := iF.add (iR.const_mul u)
    rw [integral_sub i iG,integral_add iF (iR.const_mul u),
      integral_const_mul,hR,hur]
    linarith only [hF,hG]

variable [IsProbabilityMeasure P] {μ : Measure Mark} {N : Ω → Counts} {B : Ω → Marks}

/-- The displacement is measurable for the completed law, at every output. -/
lemma measurable_displacement (hc : Inputs μ P N B) (t : Time) (u : ℝ) (y : ℤ) :
    AEStronglyMeasurable (fun ω => ((readChoice (tilted t u) t y N B ω).1 : ℝ)) P := by
  have hz := (catalogue_input_shift hc y).aemeasurable_fst
  have hm : Measurable (fun w : Counts × Marks =>
      ((tilted t u (stopped w.1 w.2 t)).1 : ℝ)) :=
    (measurable_of_countable (Int.cast : ℤ → ℝ)).comp
      ((measurable_tilted t u).fst.comp (measurable_stopped t))
  exact (hm.comp_aemeasurable hz).aestronglyMeasurable

lemma score_mean_shift (hc : Inputs μ P N B) (r u : ℝ) (y : ℤ) :
    (∫ ω, chordScore μ N B r u y ω ∂P) = ∫ ω, chordScore μ N B r u 0 ω ∂P :=
  (same_score hc .output u (chordTime μ r) y).integral_eq

end TetrominoDeposition.Sh.ChordEdge.Near
