/-
Le Chen. Square IV.2. Read every deterministic box on the product space of two actual samples,
two auxiliary halves and a test partner. The representative works for every reconstruction of
the same counts. Project the moment bound onto the original pair of samples. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.AnchorShells.FillView
public import TetrominoDeposition.Sh.AnchorShells.Twin
public import TetrominoDeposition.Sh.AnchorShells.BandFilled
public import TetrominoDeposition.Sh.AnchorShells.ProjectFamily

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Classical ENNReal

namespace TetrominoDeposition.Sh.AnchorShell

open Graphical Shells Shells.Selected Exchange
open Shells.Variables (Band Clear)
open Cell (AxisZ Copies Tag)
open Refill (Box)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {s t : ℝ} {y : ℤ} {X Y : AxisZ}

/-- One original pair, two independent half extensions, one test partner. -/
abbrev Extra (Ω : Type*) := (Ω × Ω) × AxisZ

abbrev extraLaw (P : Measure Ω) (N : Ω → Counts) := (P.prod P).prod (axisLaw P N)

abbrev threeLaw (Q : Measure Cell.RecordZ) := (Variables.pairLaw Q).prod (Q.prod Q)

def three (N : Ω → Counts) (s : ℝ) (y : ℤ) (w : (Ω × Ω) × Extra Ω) : Copies × AxisZ :=
  (twin N s y (w.1,w.2.1),w.2.2)

lemma three_mp (h : Clocks P N) (s : ℝ) (y : ℤ) :
    MeasurePreserving (three N s y) ((P.prod P).prod (extraLaw P N))
      (threeLaw (halfLaw P N)) := by
  have := axis_prob h
  exact ((twin_mp h s y).prod (MeasurePreserving.id (axisLaw P N))).comp
    (measurePreserving_prodAssoc (P.prod P) (P.prod P) (axisLaw P N)).symm

/-- For this particular box the first record is regular, admits all
boundary tests, and realizes the launch field of every filling. -/
def Realizes (Q : Box) (s : ℝ) (y : ℤ) (n f : Counts) (u : Copies) : Prop :=
  Q.Fresh n f ∧ (∃ m, Q.Filled n f m) ∧ RegularAxis u.1 ∧
    (∀ I, Clear I u.1) ∧ ∀ m, Q.Filled n f m → View s y u.1 m

def atBox (Q : Box) (s : ℝ) (y : ℤ) (u : Copies × AxisZ) : Copies :=
  filled (localLo s Q) (localHi s Q) (localSites y Q) u

lemma atBox_mp (h : Clocks P N) (Q : Box) (s : ℝ) (y : ℤ) :
    MeasurePreserving (atBox Q s y) (threeLaw (halfLaw P N)) (Variables.pairLaw (halfLaw P N)) :=
  filled_law (marked h) (localLo s Q) (localHi s Q) (localSites y Q)

lemma atBox_ae (h : Clocks P N) (Q : Box) (hr : 0 ≤ Q.r) (s : ℝ) (y : ℤ) :
    ∀ᵐ w ∂(P.prod P).prod (extraLaw P N),
      Realizes Q s y (N w.1.1) (N w.1.2) (atBox Q s y (three N s y w)) := by
  have := axis_prob h
  have hm : MeasurePreserving (fun w : (Ω × Ω) × Extra Ω => (w.1,w.2.1))
      ((P.prod P).prod (extraLaw P N)) ((P.prod P).prod (P.prod P)) :=
    measurePreserving_fst.comp (measurePreserving_prodAssoc (P.prod P) (P.prod P) (axisLaw P N)).symm
  have hquiet := (regular_ae h).and ((quiet_ae h (patchLo Q)).and (quiet_ae h (patchHi Q)))
  have hboth : ∀ᵐ w ∂P.prod P,
      (regular (N w.1) ∧ QuietAt (N w.1) (patchLo Q) ∧ QuietAt (N w.1) (patchHi Q)) ∧
       regular (N w.2) ∧ QuietAt (N w.2) (patchLo Q) ∧ QuietAt (N w.2) (patchHi Q) :=
    (Measure.quasiMeasurePreserving_fst.ae hquiet).and (Measure.quasiMeasurePreserving_snd.ae hquiet)
  filter_upwards [hm.quasiMeasurePreserving.ae (twin_ae h s y),
    Measure.quasiMeasurePreserving_fst.ae (fresh_filled_ae h Q hr),
    Measure.quasiMeasurePreserving_fst.ae hboth] with w ht hf hb
  obtain ⟨hs,hx,hy,vx,vy⟩ := ht
  obtain ⟨⟨hn,ln,rn⟩,hf',lf,rf⟩ := hb
  exact ⟨hf.1,hf.2,fill_safe (localLo s Q) (localHi s Q) (localSites y Q) hs,
    fill_clear hs hx hy (local_order hr s) (localSites y Q),
    fun _ h' => fill_view hr hn hf' ln rn lf rf vx vy hs h'⟩

open Shells.Variables (Readers pairLaw)

variable {G : Set Copies} {U : Readers} {r Z A : ℝ}

/-- Whenever a radius passes, there is a representative supporting
every deterministic consequence of the successful test at that radius. -/
def PassAt (Q : Box) (s : ℝ) (y : ℤ) (G : Set Copies) (U : Readers)
    (r Z : ℝ) (j : ℕ) (n f : Counts) :=
  ∃ u : Copies, Realizes Q s y n f u ∧ u ∈ G ∧ u ∈ Variables.good U r Z 1 j

def boxFailure (Q : ℕ → Box) (s : ℝ) (y : ℤ) (U : Readers) (r Z : ℝ) :=
  fillFailure U r Z (fun j => localLo s (Q j)) (fun j => localHi s (Q j))
    (fun j => localSites y (Q j))

lemma pass_at_ae (h : Clocks P N) (s : ℝ) (y : ℤ)
    (Q : ℕ → Box) (hQ : ∀ j, 0 ≤ (Q j).r)
    (hg : ∀ᵐ u ∂pairLaw (halfLaw P N), u ∈ G) (U : Readers) (r Z : ℝ) (j : ℕ) :
    ∀ᵐ w ∂(P.prod P).prod (extraLaw P N),
      three N s y w ∉ boxFailure Q s y U r Z j →
      PassAt (Q j) s y G U r Z j (N w.1.1) (N w.1.2) := by
  have hl := (atBox_mp h (Q j) s y).comp (three_mp h s y)
  filter_upwards [atBox_ae h (Q j) (hQ j) s y,hl.quasiMeasurePreserving.ae hg] with w h1 h2
  intro hp
  refine ⟨atBox (Q j) s y (three N s y w),h1,h2,?_⟩
  exact Classical.byContradiction fun hbad => hp hbad

theorem box_family (h : Clocks P N) (s : ℝ) (y : ℤ)
    (Q : ℕ → Box) (hQ : ∀ j, 0 ≤ (Q j).r) (ha : 0 < A) (R : Finset ℕ)
    (hg : ∀ᵐ u ∂pairLaw (halfLaw P N), u ∈ G)
    (hm : ∀ I j, Measurable (U 1 I j))
    (hb : (∫⁻ w, failureExp A R (boxFailure Q s y U r Z) w ∂threeLaw (halfLaw P N)) ≤
      ENNReal.ofReal (Real.exp R.card)) :
    ∃ E : ℕ → Set (Ω × Ω), (∀ j, MeasurableSet (E j)) ∧
      (∫⁻ w, failureExp A R E w ∂P.prod P) ≤ ENNReal.ofReal (Real.exp R.card) ∧
      ∀ j w, w ∉ E j → PassAt (Q j) s y G U r Z j (N w.1) (N w.2) := by
  have := axis_prob h
  have ht : ∀ j, MeasurableSet (boxFailure Q s y U r Z j) :=
    fillFailure_measurable (marked h) hm r Z (fun j => localLo s (Q j))
      (fun j => localHi s (Q j)) (fun j => localSites y (Q j))
  exact project_family (P.prod P) (extraLaw P N) (three_mp h s y) ht ha.le R hb
    (fun j w => PassAt (Q j) s y G U r Z j (N w.1) (N w.2))
    (pass_at_ae h s y Q hQ hg U r Z)

end TetrominoDeposition.Sh.AnchorShell
