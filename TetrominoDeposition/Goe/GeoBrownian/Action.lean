/- Le Chen. The signed variational functional at one continuum point. -/
module

public import TetrominoDeposition.Goe.GeoBrownian.Interfaces
public import TetrominoDeposition.Goe.GeoWalk.Lists
public import TetrominoDeposition.Goe.Line.Maximal

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Set Filter
namespace TetrominoDeposition.Goe.Geo.Tilt

variable {Ω S : Type} [MeasurableSpace Ω] [MeasurableSpace S]
  {P : Measure Ω} {Q : Measure S} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
  {k : ℝ → Ω → ℝ → ℝ → ℝ} {B : S → ℝ → ℝ} {h : ℝ}

def score (rev : Bool) (K : ℝ → ℝ → ℝ) (b : ℝ → ℝ) (y x : ℝ) :=
  if rev then -b x + K y x else b x + K x y

def action (rev : Bool) (K : ℝ → ℝ → ℝ) (b : ℝ → ℝ) (y : ℝ) :=
  ⨆ x, score rev K b y x

lemma action_good (cut : ContinuumCut) (hs : QuadraticStrip P k ∧ QuadraticStrip P (transposed k))
    (hb : LineBrownian Q 2 B) (hh : 0 < h)
    (mk : Measurable (k h)) (ck : ∀ ω, Continuous (Function.uncurry (k h ω)))
    (p : ℝ) (rev : Bool) (y : ℝ) :
    Measurable (fun q : Ω × S => action rev (k h q.1) (motion B p q.2) y) ∧
    ∀ᵐ q ∂P.prod Q, ∃ x, ∀ z, score rev (k h q.1) (motion B p q.2) y z ≤
      score rev (k h q.1) (motion B p q.2) y x := by
  cases rev
  · exact cut Ω S P Q k B hs.1 hb h p y hh mk ck
  · have mt : Measurable (transposed k h) := by
      unfold transposed
      exact Measurable.of_eval fun i => Measurable.of_eval fun j =>
        (measurable_pi_apply i).comp ((measurable_pi_apply j).comp mk)
    have ct (ω) : Continuous (Function.uncurry (transposed k h ω)) :=
      (ck ω).comp continuous_swap
    have g := cut Ω S P Q (transposed k) _ hs.2 (Line.line_neg hb) h (-p) y hh mt ct
    simpa only [action,score,motion,transposed,↓reduceIte,neg_add,neg_mul] using g

def Capture (rev : Bool) (K : ℝ → ℝ → ℝ) (b : ℝ → ℝ) (R y : ℝ) : Prop :=
  |y| < R ∧ (∀ x, score rev K b y x ≤ action rev K b y) ∧
    ∃ x, |x| < R ∧ score rev K b y x = action rev K b y

lemma capture {rev : Bool} {K : ℝ → ℝ → ℝ} {b : ℝ → ℝ} {y : ℝ}
    (ha : ∃ x, ∀ z, score rev K b y z ≤ score rev K b y x)
    {r : ℕ → ℝ} (hr : Tendsto r atTop atTop) : ∀ᶠ j in atTop, Capture rev K b (r j) y := by
  obtain ⟨x,hx⟩ := ha
  have H : IsGreatest (range (score rev K b y)) (score rev K b y x) :=
    ⟨mem_range_self _,by rintro _ ⟨z,rfl⟩; exact hx z⟩
  have e : action rev K b y = score rev K b y x := H.csSup_eq
  filter_upwards [hr.eventually (eventually_gt_atTop |y|),
    hr.eventually (eventually_gt_atTop |x|)] with i hy hi
  exact ⟨hy,fun z => (hx z).trans e.ge, x,hi,e.symm⟩

lemma action_neg (K : ℝ → ℝ → ℝ) (b : ℝ → ℝ) (x : ℝ) :
    action true K b x = - reverseInput K b x := by
  rw [action, reverseInput, iSup, iInf, ← Real.sSup_neg]
  congr 1
  ext t
  change (∃ y, score true K b x y = t) ↔ ∃ y, b y - K x y = -t
  apply exists_congr
  intro y
  simp only [score,↓reduceIte]
  constructor <;> intro h <;> linarith

end TetrominoDeposition.Goe.Geo.Tilt
