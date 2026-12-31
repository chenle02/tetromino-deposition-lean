/-
Le Chen. Law invariance across MarkedClocks alpha spaces of the squared offered
score differences in FlatSide.Prices, via Cell.input_law and a measurable
readScores surrogate equal to lineScore on good, exactDepth clocks.
-/
module

public import TetrominoDeposition.Exchange.PriceTable.PassageMeas
public import TetrominoDeposition.Gaussian.FlatMixed.Moments
public import TetrominoDeposition.Cell.ScoreFieldLaw
public import TetrominoDeposition.Cell.Translations

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology Classical

namespace TetrominoDeposition.Exchange.PriceIdentity

open Graphical Cell

def scoreR (n : Counts) (b : Bits) (r : Time) (i : ℤ) : ℝ :=
  (readScores (n, marks b) i (initialWindow r) .output 0).1

def profR (n : Counts) (b : Bits) (r : Time) : Profile ℝ := fun i => scoreR n b r i

def Gsq (A : Finset ℤ) (hA : A.Nonempty) (f : ℤ → ℝ) (r : Time) (c : ℤ)
    (p : Counts × Bits) : ℝ :=
  (Gaussian.offered A hA f (profR p.1 p.2 r) - scoreR p.1 p.2 r c) ^ 2

lemma scoreR_meas (r : Time) (i : ℤ) :
    Measurable (fun p : Counts × Bits => scoreR p.1 p.2 r i) := by
  have hp : Measurable (fun v : ScoreField => (v i (initialWindow r) .output 0).1) :=
    measurable_id.eval.eval.eval.eval.fst
  have hpair : Measurable (fun p : Counts × Bits => (p.1, marks p.2)) :=
    measurable_fst.prodMk (PriceTable.marks_meas.comp measurable_snd)
  exact hp.comp (scores_meas.comp hpair)

lemma profR_meas (r : Time) : Measurable (fun p : Counts × Bits => profR p.1 p.2 r) := by
  apply Measurable.of_eval
  intro i
  exact scoreR_meas r i

lemma Gsq_meas (A : Finset ℤ) (hA : A.Nonempty) (f : ℤ → ℝ) (r : Time) (c : ℤ) :
    Measurable (Gsq A hA f r c) := by
  have hoff := (Gaussian.FlatProof.offered_measurable hA f).comp (profR_meas r)
  have h1 : Measurable (fun p : Counts × Bits => profR p.1 p.2 r) := profR_meas r
  have hsub : Measurable (fun p : Counts × Bits =>
      Gaussian.offered A hA f (profR p.1 p.2 r) - scoreR p.1 p.2 r c) :=
    hoff.sub (scoreR_meas r c)
  exact hsub.pow_const 2

lemma scoreR_eq_lineScore {n : Counts} {b : Bits} {r : Time} (hn : good n)
    (he : exactDepth n) (i : ℤ) :
    scoreR n b r i = lineScore n (marks b) i (initialWindow r) .output 0 := by
  have h := congrArg (fun F : ScoreField => (F i (initialWindow r) .output 0).1)
    (scores_eq hn he (marks b))
  exact h

lemma Gsq_eq_true {n : Counts} {b : Bits} {r : Time} (hn : good n) (he : exactDepth n)
    (A : Finset ℤ) (hA : A.Nonempty) (f : ℤ → ℝ) (c : ℤ) :
    Gsq A hA f r c (n, b) =
      (Gaussian.offered A hA f
        (fun i => lineScore n (marks b) i (initialWindow r) .output 0) -
        lineScore n (marks b) c (initialWindow r) .output 0) ^ 2 := by
  have hp : profR n b r = (fun i => lineScore n (marks b) i (initialWindow r) .output 0) := by
    funext i
    exact scoreR_eq_lineScore hn he i
  simp only [Gsq, hp, scoreR_eq_lineScore hn he]

lemma integral_Gsq_eq {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure Ω'} [IsProbabilityMeasure Q]
    {N : Ω → Counts} {B : Ω → Bits} {N' : Ω' → Counts} {B' : Ω' → Bits}
    {α : unitInterval} (h1 : MarkedClocks α P N B) (h2 : MarkedClocks α Q N' B')
    (r : Time) {A : Finset ℤ} (hA : A.Nonempty) (f : ℤ → ℝ) (c : ℤ) :
    (∫ ω, Gsq A hA f r c (N ω, B ω) ∂P) = ∫ ω, Gsq A hA f r c (N' ω, B' ω) ∂Q := by
  have hID : IdentDistrib (fun ω => (N ω, B ω)) (fun ω => (N' ω, B' ω)) P Q :=
    Cell.input_law h1 h2
  have hm1 : Measurable (fun ω => (N ω, B ω)) := h1.1.1.prodMk h1.2.1
  have hm2 : Measurable (fun ω => (N' ω, B' ω)) := h2.1.1.prodMk h2.2.1
  have hG : Measurable (Gsq A hA f r c) := Gsq_meas A hA f r c
  have hg1 : AEStronglyMeasurable (Gsq A hA f r c)
      (Measure.map (fun ω => (N ω, B ω)) P) := hG.aestronglyMeasurable
  have hg2 : AEStronglyMeasurable (Gsq A hA f r c)
      (Measure.map (fun ω => (N' ω, B' ω)) Q) := hG.aestronglyMeasurable
  have e1 := integral_map hm1.aemeasurable hg1
  have e2 := integral_map hm2.aemeasurable hg2
  rw [← e1, ← e2, hID.map_eq]

lemma sq_integral_indep_law {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure Ω'} [IsProbabilityMeasure Q]
    {N : Ω → Counts} {B : Ω → Bits} {N' : Ω' → Counts} {B' : Ω' → Bits}
    {α : unitInterval} (h1 : MarkedClocks α P N B) (h2 : MarkedClocks α Q N' B')
    (r : Time) {A : Finset ℤ} (hA : A.Nonempty) (f : ℤ → ℝ) (c : ℤ) :
    (∫ ω, (Gaussian.offered A hA f
        (fun i => lineScore (N' ω) (marks (B' ω)) i (initialWindow r) .output 0) -
      lineScore (N' ω) (marks (B' ω)) c (initialWindow r) .output 0) ^ 2 ∂Q) =
    ∫ ω, (Gaussian.offered A hA f
        (fun i => lineScore (N ω) (marks (B ω)) i (initialWindow r) .output 0) -
      lineScore (N ω) (marks (B ω)) c (initialWindow r) .output 0) ^ 2 ∂P := by
  have hc1 : Graphical.Clocks P N := h1.1
  have hc2 : Graphical.Clocks Q N' := h2.1
  have he1 : (∫ ω, (Gaussian.offered A hA f
        (fun i => lineScore (N' ω) (marks (B' ω)) i (initialWindow r) .output 0) -
      lineScore (N' ω) (marks (B' ω)) c (initialWindow r) .output 0) ^ 2 ∂Q) =
      ∫ ω, Gsq A hA f r c (N' ω, B' ω) ∂Q := by
    apply integral_congr_ae
    filter_upwards [search_event hc2] with ω hw
    exact (Gsq_eq_true hw.1 hw.2 A hA f c).symm
  have he2 : (∫ ω, Gsq A hA f r c (N ω, B ω) ∂P) =
      ∫ ω, (Gaussian.offered A hA f
        (fun i => lineScore (N ω) (marks (B ω)) i (initialWindow r) .output 0) -
      lineScore (N ω) (marks (B ω)) c (initialWindow r) .output 0) ^ 2 ∂P := by
    apply integral_congr_ae
    filter_upwards [search_event hc1] with ω hw
    exact Gsq_eq_true hw.1 hw.2 A hA f c
  rw [he1, ← integral_Gsq_eq h1 h2 r hA f c, he2]

end TetrominoDeposition.Exchange.PriceIdentity
