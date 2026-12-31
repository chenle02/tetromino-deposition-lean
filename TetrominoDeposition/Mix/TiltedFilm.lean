/-
Le Chen. Towards L:mix-a38: when one interval of a film is redrawn, the
paths over the other intervals stay, and a score of the first t reads only the film up to t.
Book, Chapter 19.
-/
module

public import TetrominoDeposition.Mix.PathPiece
public import TetrominoDeposition.Shells.Tilted.FilmVariance
import TetrominoDeposition.Shells.Tilted.Renew
import TetrominoDeposition.Mix.SpeedModel

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace TetrominoDeposition.Mix.TiltedVariance

open Ages (Diagram)
open Graphical Cell Cell.Chord
open PathMotion (runs physical_mono)
open Shells.Tilted (renew excess_early)

/-- A path reads only the launches in its window. -/
lemma route_transfer {n n' : Counts} {b b' : Marks} {s : Time} {x : ℤ} {w : Set Time}
    {cs : List ℤ} {y z : ℤ} (h : Route n b s x w cs y z)
    (e : ∀ u ∈ w, ∀ a g, fires n b a u g ↔ fires n' b' a u g)
    (hw : ∀ u ∈ w, Ioo s u ⊆ w) : Route n' b' s x w cs y z := by
  have cov : ∀ {w : Set Time}, (∀ u ∈ w, ∀ a g, fires n b a u g ↔ fires n' b' a u g) →
      ∀ x, ∀ u ∈ w, (cover n b x u ↔ cover n' b' x u) := by
    intro w e x u hu
    unfold cover
    exact exists_congr fun a => exists_congr fun g => and_congr_left' (e u hu a g)
  induction h with
  | stop no => exact .stop fun u hu hc => no u hu ((cov e _ u hu).2 hc)
  | @step y w u i g c rest x q hu fire hit last read _ ih =>
    refine .step hu ((e u hu _ _).1 fire) hit (fun v hv hc => last v hv ((cov e _ v hv).2 hc))
      read (ih (fun v hv => e v (hw u hu hv)) fun v hv t ht => ⟨ht.1, ht.2.trans hv.2⟩)

/-- Outside the interval (t, t + s] the redrawn film has the launches of f. -/
lemma renew_fires {f g : Film} {t s : Time} (hF : readyFilm (renew t s f g)) (hf : readyFilm f)
    {r : Time} (hr : 0 < r) (ho : r ≤ t ∨ t + s < r) (a : ℤ) (m : Mark) :
    fires (frames f) (marks (flags f)) a r m ↔
      fires (frames (renew t s f g)) (marks (flags (renew t s f g))) a r m := by
  have ho' : ¬(-((t:ℝ) + s) ≤ -(r:ℝ) ∧ -(r:ℝ) < -t) := by
    rintro ⟨h₁, h₂⟩
    rcases ho with h | h
    · have : (r:ℝ) ≤ t := NNReal.coe_le_coe.2 h
      linarith
    · have : ((t + s : Time):ℝ) < r := NNReal.coe_lt_coe.2 h
      push_cast at this
      linarith
  have h := fun e => Shells.Tilted.renew_launch (u := stored frames flags f)
    (u' := stored frames flags f) hF.1.1 hf.1.1
    (neg_neg_of_pos (NNReal.coe_pos.2 hr)) ho' (a, e)
  simp only [Shells.PassageAgreement.launch_iff hf.1.1,
    Shells.PassageAgreement.launch_iff hF.1.1, Shells.PassageAgreement.colour] at h
  have h₁ : ring (frames f) a r ↔ ring (frames (renew t s f g)) a r :=
    ⟨fun q => ((h _).1 ⟨q, rfl⟩).1, fun q => ((h _).2 ⟨q, rfl⟩).1⟩
  unfold fires
  constructor
  · rintro ⟨q, rfl⟩
    exact ⟨h₁.1 q, congrArg cell ((h _).1 ⟨q, rfl⟩).2⟩
  · rintro ⟨q, rfl⟩
    exact ⟨h₁.2 q, congrArg cell ((h _).2 ⟨q, rfl⟩).2⟩

lemma physical_nat {S : Type*} [MeasurableSpace S] (X : Diagram S) {r : ℝ} (hr : 0 ≤ r) (n : ℕ) :
    X.physical (n * r) = n * X.physical r := by
  induction n with
  | zero => simp [Diagram.physical]
  | succ n ih =>
    rw [show ((n+1:ℕ):ℝ) * r = n * r + r by push_cast; ring, X.physical_add (by positivity) hr,
      ih]
    push_cast
    ring

/-- The paths over the interval j stay when the interval i is redrawn. -/
lemma runs_renew {X : Diagram Film} (hN : X.N = frames) (hB : X.B = flags) {r : ℝ} (hr : 0 ≤ r)
    {f g : Film} {i j : ℕ} (hij : j ≠ i)
    (hF : readyFilm (renew (i * X.physical r) (X.physical r) f g)) (hf : readyFilm f)
    {l : List ℤ} {x y q : ℤ} (h : runs X f (j * r) ((j+1:ℕ) * r) l x y q) :
    runs X (renew (i * X.physical r) (X.physical r) f g) (j * r) ((j+1:ℕ) * r) l x y q := by
  unfold runs at h ⊢
  rw [hN, hB] at h ⊢
  refine route_transfer h (fun u hu a m => ?_) fun u hu v hv => ⟨hv.1, hv.2.le.trans hu.2⟩
  rw [physical_nat X hr, physical_nat X hr] at hu
  refine renew_fires hF hf (zero_le.trans_lt hu.1) ?_ a m
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · left
    refine hu.2.trans (mul_le_mul_of_nonneg_right ?_ zero_le)
    exact_mod_cast hlt
  · right
    refine lt_of_le_of_lt ?_ hu.1
    calc (i:Time) * X.physical r + X.physical r = ((i+1:ℕ):Time) * X.physical r := by
          push_cast; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hgt) zero_le

/-- The score at the origin of the first s reads only the film up to s. -/
lemma score_early {X : Diagram Film} (hN : X.N = frames) (hB : X.B = flags) {f g : Film}
    (hf : readyFilm f) (hg : readyFilm g) {s : ℝ}
    (h : early (X.physical s) f = early (X.physical s) g) (u : ℝ) :
    X.score 0 s u 0 f = X.score 0 s u 0 g := by
  have e := excess_early (v := fun _ => 0) hf hg h (u / X.d)
  simp only [Shells.Tilted.excess, mul_zero, sub_zero] at e
  rw [score_zero, hN, hB]
  exact congrArg (fun z => X.d * z - X.drift * s) e

end TetrominoDeposition.Mix.TiltedVariance
