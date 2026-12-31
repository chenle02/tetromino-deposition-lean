/-
Le Chen. WbMeas models for gBot, kBotJ and gvBot on good-clock sets at moving cut.
-/

module
public import TetrominoDeposition.Exchange.PriceIdentity.BelowStep
public import TetrominoDeposition.Exchange.PriceTable.JointGVal

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology Classical

namespace TetrominoDeposition.Exchange.PriceIdentity

open Graphical Cell PriceTable

namespace BelowMeas

variable {Ω : Type*} [MeasurableSpace Ω] {S : Set Ω}

def stayUpW {F : Ω → ℤ → WithBot ℝ} (hF : ∀ z, WbMeas S (fun ω => F ω z))
    (a y : ℤ) : WbMeas S (fun ω => stayUp a (F ω) y) := by
  by_cases hy : y = a
  · subst y
    apply WbMeas.congr (WbMeas.addW (hF a) (WbMeas.constW 1))
    intro ω _
    rw [stayUp_at]
    norm_num
  · apply WbMeas.congr (hF y)
    intro ω _
    rw [stayUp_ne hy]

def jUpW (m : Bool) {F : Ω → ℤ → WithBot ℝ}
    (hF : ∀ z, WbMeas S (fun ω => F ω z)) (a y : ℤ) :
    WbMeas S (fun ω => jUp m a (F ω) y) := by
  cases m with
  | true =>
    apply WbMeas.congr (launchArrG hF a y)
    intro ω _
    rw [jUp_true]
  | false =>
    apply WbMeas.congr (stayUpW hF a y)
    intro ω _
    rw [jUp_false]

def gvShiftW (m : Bool) {F : Ω → ℤ → WithBot ℝ} {lab : Ω → ℤ → Option Bool}
    (hF : ∀ z, WbMeas S (fun ω => F ω z))
    (hLab : ∀ (z : ℤ) (b0 : Bool), MeasurableSet {ω | ω ∈ S ∧ lab ω z = some b0})
    (hS : MeasurableSet S) (a y : ℤ) :
    WbMeas S (fun ω => PriceSample.shiftArr (jUp m a (F ω))
      (gvLab m a (F ω) (lab ω)) y) := by
  cases m with
  | true =>
    apply WbMeas.congr (shiftLaunchG hF hLab hS a y)
    intro ω _
    rfl
  | false =>
    apply BelowMeas.shiftArrW (F := fun ω z => stayUp a (F ω) z) (lab := lab) _ hLab hS y
    · intro z
      exact stayUpW hF a z

lemma jUp_of_F_support_finite {F : ℤ → WithBot ℝ}
    (hF : {z : ℤ | F z ≠ ⊥}.Finite) (m : Bool) (a : ℤ) :
    {z : ℤ | PriceSample.shiftArr (jUp m a F) (lab : ℤ → Option Bool) z ≠ ⊥}.Finite := by
  apply shiftArr_support_finite
  exact jUp_support_finite hF m a

def kBotJW {F H : Ω → ℤ → WithBot ℝ} {lab : Ω → ℤ → Option Bool} {m : Bool} {a : ℤ}
    (hF : ∀ z, WbMeas S (fun ω => F ω z))
    (hFfin : ∀ ω ∈ S, {z : ℤ | F ω z ≠ ⊥}.Finite)
    (hLab : ∀ (z : ℤ) (b0 : Bool), MeasurableSet {ω | ω ∈ S ∧ lab ω z = some b0})
    (hH : ∀ y, WbMeas S (fun ω => H ω y))
    (hS : MeasurableSet S) :
    WbMeas S (fun ω => kBotJ m a (F ω) (H ω) (lab ω)) := by
  have hP : ∀ z, WbMeas S (fun ω => PriceSample.shiftArr (F ω) (lab ω) z) := by
    intro z
    exact BelowMeas.shiftArrW (F := F) (lab := lab) hF hLab hS z
  have hLA : ∀ z, WbMeas S (fun ω => jUp m a (PriceSample.shiftArr (F ω) (lab ω)) z) := by
    intro z
    exact jUpW m hP a z
  unfold kBotJ gSup
  apply WbMeas.sSupZ hS (fun y => WbMeas.addW (hLA y) (hH y))
  intro ω hω
  apply range_add_left_finite
  apply jUp_support_finite
  exact shiftArr_support_finite (hFfin ω hω) (lab ω)

def gvBotW {F H : Ω → ℤ → WithBot ℝ} {lab : Ω → ℤ → Option Bool} {m : Bool} {a : ℤ}
    (hF : ∀ z, WbMeas S (fun ω => F ω z))
    (hFfin : ∀ ω ∈ S, {z : ℤ | F ω z ≠ ⊥}.Finite)
    (hLab : ∀ (z : ℤ) (b0 : Bool), MeasurableSet {ω | ω ∈ S ∧ lab ω z = some b0})
    (hH : ∀ y, WbMeas S (fun ω => H ω y))
    (hS : MeasurableSet S) :
    WbMeas S (fun ω => gvBot m a (F ω) (H ω) (lab ω)) := by
  have hsh : ∀ y, WbMeas S (fun ω => PriceSample.shiftArr (jUp m a (F ω))
      (gvLab m a (F ω) (lab ω)) y) :=
    fun y => gvShiftW m hF hLab hS a y
  rw [show (fun ω => gvBot m a (F ω) (H ω) (lab ω)) =
      (fun ω => gSup (PriceSample.shiftArr (jUp m a (F ω)) (gvLab m a (F ω) (lab ω))) (H ω))
      from funext (fun ω => gvBot_eq m a (F ω) (H ω) (lab ω))]
  unfold gSup
  apply WbMeas.sSupZ hS (fun y => WbMeas.addW (hsh y) (hH y))
  intro ω hω
  apply range_add_left_finite
  exact jUp_of_F_support_finite (hFfin ω hω) m a


variable {N : Ω → Counts} {B : Ω → Bits} {rfun : Ω → ℝ} {hor : Time} {horReal : ℝ}
    {l : Ordered.Offers} {bp : ℝ}

def fArrW_at {N : Ω → Counts} {B : Ω → Bits} {rfun : Ω → ℝ}
    (hN : Measurable N) (hB : Measurable B) (hrfun : Measurable rfun)
    (hor : Time) (horReal : ℝ) (hhor : (hor : ℝ) = horReal) (hhr0 : 0 ≤ horReal)
    (l : Ordered.Offers) (bp : ℝ) (z : ℤ) (hS : MeasurableSet S)
    (hg : ∀ ω ∈ S, good (N ω)) :
    WbMeas S (fun ω => PriceSample.fArr (N ω) (B ω) (rfun ω).toNNReal hor l bp z) := by
  exact fArrJ hN hB hrfun hor horReal hhor hhr0 l (bpf := fun _ => bp) measurable_const z hS hg

lemma labAt_sets_meas {N : Ω → Counts} {B : Ω → Bits} {rfun : Ω → ℝ}
    (hN : Measurable N) (hB : Measurable B) (hrfun : Measurable rfun)
    (hor : Time) (horReal : ℝ) (hhor : (hor : ℝ) = horReal) (hhr0 : 0 ≤ horReal)
    (l : Ordered.Offers) (bp : ℝ) (z : ℤ) (hS : MeasurableSet S)
    (hg : ∀ ω ∈ S, good (N ω)) :
    ∀ b0 : Bool, MeasurableSet {ω | ω ∈ S ∧ PriceSample.labAt (N ω) (B ω)
      (rfun ω).toNNReal hor l bp z = some b0} := by
  intro b0
  cases b0 with
  | false => exact labJ_set_measJ (hor := hor) (l := l) (y := z) hrfun measurable_const horReal hhor hhr0 hN hB hS hg
  | true => exact labA_set_measJ (hor := hor) (l := l) (y := z) hrfun measurable_const horReal hhor hhr0 hN hB hS hg

lemma fArr_support_on {N : Ω → Counts} {B : Ω → Bits} {rfun : Ω → ℝ}
    {hor : Time} {l : Ordered.Offers} {bp : ℝ}
    (hg : ∀ ω ∈ S, good (N ω)) :
    ∀ ω ∈ S, {z : ℤ | PriceSample.fArr (N ω) (B ω) (rfun ω).toNNReal hor l bp z ≠ ⊥}.Finite := by
  intro ω hω
  exact PriceTable.fArr_support_finite_all (hg ω hω) ((rfun ω).toNNReal) hor l bp

def gBotW {N : Ω → Counts} {B : Ω → Bits} {rfun : Ω → ℝ}
    (hN : Measurable N) (hB : Measurable B) (hrfun : Measurable rfun)
    (hor : Time) (horReal : ℝ) (hhor : (hor : ℝ) = horReal) (hhr0 : 0 ≤ horReal)
    (l : Ordered.Offers) (bp : ℝ) (hS : MeasurableSet S)
    (hg : ∀ ω ∈ S, good (N ω)) :
    WbMeas S (fun ω => gBot (N ω) (B ω) (rfun ω).toNNReal hor l bp) := by
  have hF : ∀ z, WbMeas S (fun ω => PriceSample.fArr (N ω) (B ω) (rfun ω).toNNReal hor l bp z) :=
    fun z => fArrW_at hN hB hrfun hor horReal hhor hhr0 l bp z hS hg
  have hLab : ∀ (z : ℤ) (b0 : Bool), MeasurableSet {ω | ω ∈ S ∧ PriceSample.labAt (N ω)
      (B ω) (rfun ω).toNNReal hor l bp z = some b0} :=
    fun z b0 => labAt_sets_meas hN hB hrfun hor horReal hhor hhr0 l bp z hS hg b0
  have hP : ∀ y, WbMeas S (fun ω =>
      PriceSample.shiftArr (PriceSample.fArr (N ω) (B ω) (rfun ω).toNNReal hor l bp)
        (PriceSample.labAt (N ω) (B ω) (rfun ω).toNNReal hor l bp) y) :=
    fun y => BelowMeas.shiftArrW (F := fun ω z => PriceSample.fArr (N ω) (B ω) (rfun ω).toNNReal hor l bp z)
      (lab := fun ω z => PriceSample.labAt (N ω) (B ω) (rfun ω).toNNReal hor l bp z) hF hLab hS y
  unfold gBot
  apply WbMeas.sSupZ hS (fun y => WbMeas.addW (hP y) (hMaxJ hN hB hrfun y hS hg))
  intro ω hω
  exact gBot_range_finite (hg ω hω) ((rfun ω).toNNReal) hor l bp

end BelowMeas

end TetrominoDeposition.Exchange.PriceIdentity
