/-
Le Chen. Finite-box acceleration of marked clocks on the line. Book, Chapter 13. For the
change of experiment and constants.
-/
module

public import TetrominoDeposition.Cell.MaskReader

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

open Retention
open scoped ENNReal

variable {p : ParentHistory} {n : Counts} {K L : Bits} {r T v : Time}
  {u : ℝ} {J : List Slot} {z : Slot} {i : ℤ} {Λ : Finset ℤ}
  {x : TrialField} {α β δ : unitInterval}

lemma measurable_run {S W : Type*} [MeasurableSpace S] [MeasurableSpace W]
    {E : S → Slot → Retention.Rule} {Y : S → TrialField}
    (he : ∀ i a, Measurable fun ω => E ω i a) (hy : Measurable Y)
    (δ : unitInterval) (J : List Slot) (b : State)
    (F : State → S → W) (hf : ∀ s, Measurable (F s)) :
    Measurable fun ω => F (run δ true (J.map (E ω)) b (J.map (Y ω))) ω := by
  induction J generalizing b with
  | nil => exact hf b
  | cons z J ih =>
    let next (p : Bool × Trial) :=
      let e := fun _ : List Bool => p.1
      advance δ e b (p.2.1 || (true && active e b && p.2.2))
    let G (p : S × Bool × Trial) :=
      F (run δ true (J.map (E p.1)) (next p.2) (J.map (Y p.1))) p.1
    have mg : Measurable G := measurable_from_prod_countable_left fun p => ih (next p)
    exact mg.comp (measurable_id.prodMk ((he z b.past).prodMk hy.eval))

def readRule (u : ℝ) (r T : Time) (J : List Slot)
    (a : ParentHistory × TrialField) (z : Slot) : Retention.Rule := fun l =>
  readEligible u r T a.1
    (writeMask J (exteriorMask J (keepMask a.2)) l.reverse) z

lemma test_pair_meas {S : Type*} [MeasurableSpace S] {F : ParentHistory → Bits → Bool}
    (hf : Measurable fun a : ParentHistory × Bits => F a.1 a.2)
    {p : S → ParentHistory} {k : S → Bits} (hp : Measurable p) (hk : Measurable k) :
    Measurable fun a => F (p a) (k a) := hf.comp (hp.prodMk hk)

lemma readRule_meas (u : ℝ) (r T : Time) (J : List Slot) (z : Slot) (l : List Bool) :
    Measurable fun a => readRule u r T J a z l := by
  unfold readRule
  have hm : Measurable fun a : ParentHistory × TrialField =>
      writeMask J (exteriorMask J (keepMask a.2)) l.reverse :=
    (write_meas J l.reverse).comp ((outside_meas J).comp (keep_meas.comp measurable_snd))
  exact test_pair_meas (F:=fun p k => readEligible u r T p k z)
    (readEligible_meas u r T z) measurable_fst hm

def readDecision (δ : unitInterval) (u : ℝ) (r T : Time) (J : List Slot)
    (a : ParentHistory × TrialField) : State :=
  run δ true (J.map (readRule u r T J a)) initial (J.map a.2)

lemma readDecision_eq (h : chronology Λ r T p.1.1 J) (hp : good p.1.1)
    (δ : unitInterval) (u : ℝ) (x : TrialField) :
    readDecision δ u r T J (p,x) = decision δ u r T p J x := by
  let k := exteriorMask J (keepMask x)
  have he : J.map (readRule u r T J (p,x)) = J.map (slotRule u r T p J k) :=
    List.map_congr_left fun z hz => funext fun l =>
      h.read_eligible hp hz u (writeMask J k l.reverse)
  exact congrArg (fun L => run δ true L initial (J.map x)) he

end TetrominoDeposition.Cell
