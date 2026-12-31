/-
Le Chen. I4b, following SQ1 Q5d(c). Slab geometry and cuts from Sh/Scales/TestSlab.
Adapted for the anchor field from this project's Ages modules, StickyClock, UprightScales,
PathTest, SlabScore, SlabCut and SlabSuffix. Adapted from Sh/Decay/NoRow/Slab.lean for the
upright bar (move reward 3/4).
-/
module

public import TetrominoDeposition.Sh.UprightSecants.Decay.PartsTarget
public import TetrominoDeposition.Sh.AnchorLawsProof
public import TetrominoDeposition.Sh.UprightScales.Ordered
public import TetrominoDeposition.Sh.Scores
public import TetrominoDeposition.Sh.Cut
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Sh.UprightSecants.Decay.NoRowProof

open Graphical Cell

universe v

abbrev LineInput := (AnchorLaws.{v} ∧ AnchorRestart.{v}) ∧ Inputs.{v}

structure Diagram (Ω : Type*) [MeasurableSpace Ω] where
  law : Measure Ω
  prob : IsProbabilityMeasure law
  N : Ω → Counts
  clocks : Clocks law N
  heights : Time → ℝ
  tilts : Time → ℝ

attribute [instance] Diagram.prob

namespace Diagram

variable {Ω : Type*} [MeasurableSpace Ω] (X : Diagram Ω)

structure KernelInput : Prop where
  regular : ∀ᵐ ω ∂X.law, good (X.N ω) ∧ exactDepth (X.N ω)

def physical (_X : Diagram Ω) (s : ℝ) : Time := s.toNNReal

def slab (a p : ℝ) : Window := moveWindow (X.physical a) (initialWindow (X.physical p))

def speed := Upright.Growth.speed X.law X.N

def score (a p u : ℝ) (y : ℤ) (ω : Ω) : ℝ :=
  Sh.score (3/4) (X.N ω) full y (X.slab a p) .output u

abbrev slabWeight (a p : ℝ) (x y : ℤ) (ω : Ω) :=
  best (3/4) (X.N ω) full (X.slab a p).val.1 (X.slab a p).val.2 x y

def HasScore (a p u : ℝ) (x y : ℤ) (ω : Ω) (q : ℝ) : Prop :=
  ∃ k : ℝ, X.slabWeight a p x y ω = ↑k ∧ q = k + u * ((x : ℝ) - y)

def mean (p u : ℝ) : ℝ := ∫ ω, X.score 0 p u 0 ω ∂X.law

def fluct (t u : ℝ) := ∫ ω, |X.score 0 t u 0 ω - X.mean t u| ∂X.law

def height (t : ℝ) := X.heights (X.physical t)
def tilt (t : ℝ) := X.tilts (X.physical t)
def width (t : ℝ) := X.height t / X.tilt t

def evolve (t : ℝ) (P : Profile ℝ) (ω : Ω) := run (3/4) (X.N ω) full 0 P (X.physical t)

def current (t : ℝ) (i : ℤ) (z : Profile ℝ × Ω) : ℝ :=
  X.evolve t z.1 z.2 i - z.1 i - t * X.speed 0

def shortfall (u r : ℝ) (ω : Ω) := max (r * X.speed u - X.score 0 r u 0 ω) 0

def success (a p u B : ℝ) (x y : ℤ) : Set Ω :=
  {ω | ∃ q, X.HasScore a p u x y ω q ∧ p*X.speed u-B ≤ q}

variable {X} {ω : Ω} {a p r u q q' : ℝ} {x y z : ℤ}

lemma HasScore.unique (h : X.HasScore a p u x y ω q)
    (h' : X.HasScore a p u x y ω q') : q = q' := by
  obtain ⟨k,hk,rfl⟩ := h
  obtain ⟨j,hj,rfl⟩ := h'
  rw [WithBot.coe_inj.mp (hk.symm.trans hj)]

lemma HasScore.tilt (h : X.HasScore a p u x y ω q) (v : ℝ) :
    X.HasScore a p v x y ω (q + (v-u) * ((x : ℝ) - y)) := by
  obtain ⟨k,hk,rfl⟩ := h
  exact ⟨k,hk,by ring⟩

lemma HasScore.add_tilt (h : X.HasScore a p u x y ω q) (l : ℝ) :
    X.HasScore a p (u+l) x y ω (q + l * ((x : ℝ) - y)) := by
  simpa only [add_sub_cancel_left] using h.tilt (u+l)

lemma HasScore.sub_tilt (h : X.HasScore a p u x y ω q) (l : ℝ) :
    X.HasScore a p (u-l) x y ω (q - l * ((x : ℝ) - y)) := by
  simpa only [sub_eq_add_neg,neg_mul] using h.add_tilt (-l)

lemma HasScore.le_score (h : X.HasScore a p u x y ω q)
    (hn : good (X.N ω)) (hd : exactDepth (X.N ω)) : q ≤ X.score a p u y ω := by
  obtain ⟨k,hk,rfl⟩ := h
  apply (score_max hn hd (ρ := 3/4) (by constructor <;> norm_num) full y (X.slab a p) .output u).2
  exact ⟨x-y,k,by simpa [EndFixed.start,EndFixed.finish] using hk,
    by simp [EndFixed.start,EndFixed.finish]⟩

lemma score_winner (hn : good (X.N ω)) (hd : exactDepth (X.N ω)) (a p u : ℝ) (y : ℤ) :
    ∃ x : ℤ, X.HasScore a p u x y ω (X.score a p u y ω) := by
  obtain ⟨i,k,hk,he⟩ := (score_max hn hd (ρ := 3/4) (by constructor <;> norm_num) full y
    (X.slab a p) .output u).1
  exact ⟨y+i,k,hk,he⟩

lemma score_isGreatest (hn : good (X.N ω)) (hd : exactDepth (X.N ω)) (a p u : ℝ) (y : ℤ) :
    IsGreatest {q | ∃ x, X.HasScore a p u x y ω q} (X.score a p u y ω) :=
  ⟨score_winner hn hd a p u y, fun _ ⟨_,h⟩ => h.le_score hn hd⟩

lemma physical_add (X : Diagram Ω) (ha : 0 ≤ a) (hp : 0 ≤ p) :
    X.physical (a+p) = X.physical a + X.physical p := Real.toNNReal_add ha hp

lemma physical_mono (X : Diagram Ω) : Monotone X.physical :=
  fun _ _ h => Real.toNNReal_mono h

lemma slab_start (X : Diagram Ω) (a p : ℝ) :
    (X.slab a p).val.1 = X.physical a := by
  simp only [slab,moveWindow,initialWindow,add_zero]

lemma slab_finish (X : Diagram Ω) (ha : 0 ≤ a) (hp : 0 ≤ p) :
    (X.slab a p).val.2 = X.physical (a+p) :=
  (X.physical_add ha hp).symm

/-- The launch at the cut belongs to the first slab. -/
lemma slabWeight_cut (hn : good (X.N ω)) (ha : 0 ≤ a) (hp : 0 ≤ p) (hr : 0 ≤ r)
    (x y : ℤ) :
    IsGreatest (range fun z => X.slabWeight a p x z ω + X.slabWeight (a+p) r z y ω)
      (X.slabWeight a (p+r) x y ω) := by
  unfold slabWeight
  rw [X.slab_finish ha (add_nonneg hp hr),← add_assoc,slab_start]
  simp only [slab_start,X.slab_finish ha hp,X.slab_finish (add_nonneg ha hp) hr]
  exact (cutLaw (3/4) (by constructor <;> norm_num) _ hn full _ _ _ (by rw [X.physical_add ha hp]; exact le_self_add)
    (by rw [X.physical_add (add_nonneg ha hp) hr]; exact le_self_add) x y).2

/-- An arbitrary common site gives a lower bound on the optimal full reward. -/
lemma HasScore.join (h : X.HasScore a p u x z ω q) (h' : X.HasScore (a+p) r u z y ω q')
    (hn : good (X.N ω)) (ha : 0 ≤ a) (hp : 0 ≤ p) (hr : 0 ≤ r) :
    ∃ Q, X.HasScore a (p+r) u x y ω Q ∧ q + q' ≤ Q := by
  obtain ⟨k,hk,rfl⟩ := h
  obtain ⟨j,hj,rfl⟩ := h'
  have hle : X.slabWeight a p x z ω + X.slabWeight (a+p) r z y ω ≤
      X.slabWeight a (p+r) x y ω := (slabWeight_cut hn ha hp hr x y).2 ⟨z,rfl⟩
  unfold slabWeight at hle hk hj
  rw [hk,hj,← WithBot.coe_add] at hle
  obtain ⟨m,hm⟩ := WithBot.ne_bot_iff_exists.mp
    (ne_bot_of_gt ((WithBot.bot_lt_coe _).trans_le hle))
  rw [← hm,WithBot.coe_le_coe] at hle
  refine ⟨_,⟨m,hm.symm,rfl⟩,?_⟩

  linarith only [hle]

/-- At some common site both optimal legs realize the full reward exactly. -/
lemma HasScore.cut (h : X.HasScore a (p+r) u x y ω q)
    (hn : good (X.N ω)) (ha : 0 ≤ a) (hp : 0 ≤ p) (hr : 0 ≤ r) :
    ∃ z b c, X.HasScore a p u x z ω b ∧ X.HasScore (a+p) r u z y ω c ∧ q = b+c := by
  obtain ⟨k,hk,rfl⟩ := h
  obtain ⟨z,hz⟩ := (slabWeight_cut hn ha hp hr x y).1
  unfold slabWeight at hk
  dsimp only [slabWeight] at hz
  rw [hk] at hz
  obtain ⟨i,hi⟩ := WithBot.ne_bot_iff_exists.mp
    (show X.slabWeight a p x z ω ≠ ⊥ from by
      unfold slabWeight
      intro he
      simp [he] at hz)
  obtain ⟨j,hj⟩ := WithBot.ne_bot_iff_exists.mp
    (show X.slabWeight (a+p) r z y ω ≠ ⊥ from by
      unfold slabWeight
      intro he
      simp [he] at hz)
  unfold slabWeight at hi hj
  rw [← hi,← hj,← WithBot.coe_add,WithBot.coe_inj] at hz
  refine ⟨z,_,_,⟨i,hi.symm,rfl⟩,⟨j,hj.symm,rfl⟩,?_⟩
  rw [← hz]
  ring

variable {e : ℝ}

lemma HasScore.prepend (h : X.HasScore (a+p) r u x y ω q)
    (hn : good (X.N ω)) (hd : exactDepth (X.N ω)) (ha : 0 ≤ a) (hp : 0 ≤ p) (hr : 0 ≤ r) :
    X.score a p u x ω + q ≤ X.score a (p+r) u y ω := by
  obtain ⟨_,hw⟩ := score_winner hn hd a p u x
  obtain ⟨_,hQ,hle⟩ := hw.join h hn ha hp hr
  exact hle.trans (hQ.le_score hn hd)

lemma score_cut (hn : good (X.N ω)) (hd : exactDepth (X.N ω))
    (ha : 0 ≤ a) (hp : 0 ≤ p) (hr : 0 ≤ r) (u : ℝ) (y : ℤ) :
    ∃ x q, X.HasScore (a+p) r u x y ω q ∧
      X.score a p u x ω + q = X.score a (p+r) u y ω := by
  obtain ⟨_,hw⟩ := score_winner hn hd a (p+r) u y
  obtain ⟨x,b,q,hb,hq,he⟩ := hw.cut hn ha hp hr
  exact ⟨x,q,hq,le_antisymm (hq.prepend hn hd ha hp hr)
    (he.le.trans (add_le_add (hb.le_score hn hd) le_rfl))⟩

end Diagram

end TetrominoDeposition.Sh.UprightSecants.Decay.NoRowProof
