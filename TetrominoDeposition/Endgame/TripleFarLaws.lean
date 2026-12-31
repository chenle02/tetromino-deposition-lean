/-
Le Chen. Read the fresh covariance and the two age covariances on the same samples. Book,
Chapter 16.
-/
module

public import TetrominoDeposition.Endgame.TripleFarTarget
public import TetrominoDeposition.Endgame.TripleRestrictionClosure

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter

namespace TetrominoDeposition.Endgame.Triple

lemma measurable_readEnds (r : ℕ) : Measurable (readEnds r) := by
  have hx (j : ℤ) : Measurable (fun s : MiddleSample => s.2.1 j) :=
    (measurable_pi_apply j).comp measurable_snd.fst
  exact (measurable_readMiddle r).prodMk ((hx (r / 2 : ℕ)).sub (hx (-((r / 2 : ℕ) : ℤ))))

namespace Far

def delta (s : FarSample) : ℝ := s.1 .walkPlus - s.1 .walkMinus
def gain (s : FarSample) : ℝ := s.1 .gainTwo - s.1 .gainZero
def jump (s : FarSample) : ℝ := s.1 .gainPlus - s.1 .gainMinus

lemma measurable_loss (i : CutGain) : Measurable (fun s : FarSample => s.2.2 i) :=
  (measurable_pi_apply i).comp measurable_snd.snd

lemma measurable_cutG : Measurable cutG :=
  (((measurable_pi_apply Middle.gainTwo).comp measurable_fst).sub (measurable_loss .two)).sub
    (((measurable_pi_apply Middle.gainZero).comp measurable_fst).sub (measurable_loss .zero))

lemma measurable_cutJ : Measurable cutJ :=
  (((measurable_pi_apply Middle.gainPlus).comp measurable_fst).sub (measurable_loss .plus)).sub
    (((measurable_pi_apply Middle.gainMinus).comp measurable_fst).sub (measurable_loss .minus))

variable {κ : ℕ → Measure AgeSample} {m r : ℕ} {M : Measure MiddleSample}
  {F : Measure FreshSample} {Λ : Measure FarSample}

lemma raw_law (h : Λ.map (fun s => (s.1, s.2.1)) = M.map (readEnds r)) :
    Λ.map Prod.fst = M.map (readMiddle r) := by
  have e := congrArg (Measure.map Prod.fst) h
  rw [Measure.map_map measurable_fst (measurable_fst.prodMk measurable_snd.fst),
    Measure.map_map measurable_fst (measurable_readEnds r)] at e
  exact e

/-- Both ages and the middle term can be evaluated on the extended law. -/
lemma raw_cov (h : Λ.map Prod.fst = M.map (readMiddle r))
    {f g : (Middle → ℝ) → ℝ} (hf : Measurable f) (hg : Measurable g) :
    covariance (fun s => f s.1) (fun s => g s.1) Λ =
      covariance (fun s => f (readMiddle r s)) (fun s => g (readMiddle r s)) M := by
  have e := congrArg (covariance f g) h
  rw [covariance_map_fun hf.aestronglyMeasurable hg.aestronglyMeasurable
    measurable_fst.aemeasurable, covariance_map_fun hf.aestronglyMeasurable
      hg.aestronglyMeasurable (measurable_readMiddle r).aemeasurable] at e
  exact e

/-- The two copies of the height at the pin cancel pointwise. -/
lemma middle_eq (h : Λ.map Prod.fst = M.map (readMiddle r)) :
    middleCov r M = covariance gain (fun s => (delta s + jump s) ^ 2) Λ := by
  have a (i : Middle) : Measurable (fun x : Middle → ℝ => x i) := measurable_pi_apply i
  refine Eq.trans ?_ (raw_cov h ((a .gainTwo).sub (a .gainZero))
    ((((a .walkPlus).sub (a .walkMinus)).add
      ((a .gainPlus).sub (a .gainMinus))).pow_const (2 : ℕ))).symm
  unfold middleCov
  congr 1
  funext s
  simp only [profile, Pi.add_apply, Pi.sub_apply, readMiddle]
  ring

lemma age_map {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {p : Ω → AgeSample} (hp : Measurable p) (h : μ.map p = κ m) (r : ℕ) :
    ageCov κ m r = covariance (fun s => (p s).2)
      (fun s => ((p s).1 r - (p s).1 (-(r : ℤ))) ^ 2) μ := by
  have a (i : ℤ) : Measurable (fun s : AgeSample => s.1 i) :=
    (measurable_pi_apply i).comp measurable_fst
  unfold ageCov
  rw [← h]
  exact covariance_map_fun measurable_snd.aestronglyMeasurable
    (((a r).sub (a (- (r : ℤ)))).pow_const (2 : ℕ)).aestronglyMeasurable hp.aemeasurable

lemma fresh_eq (h : F.map (fun s => (s.2.1, s.2.2)) = κ m) (r : ℕ) :
    freshCov r F = ageCov κ m r :=
  (age_map (measurable_snd.fst.prodMk measurable_snd.snd) h r).symm

lemma age_eq (h : Λ.map Prod.fst = M.map (readMiddle r)) (i : Middle)
    (ha : M.map (fun s => (s.2.1, readMiddle r s i)) = κ m) :
    ageCov κ m r = covariance (fun s => s.1 i) (fun s => delta s ^ 2) Λ := by
  have a (j : Middle) : Measurable (fun x : Middle → ℝ => x j) := measurable_pi_apply j
  exact (age_map (measurable_snd.fst.prodMk ((a i).comp (measurable_readMiddle r))) ha r).trans
    (raw_cov h (a i) (((a .walkPlus).sub (a .walkMinus)).pow_const (2 : ℕ))).symm

end Far

end TetrominoDeposition.Endgame.Triple
