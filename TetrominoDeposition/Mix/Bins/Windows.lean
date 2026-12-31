/-
Le Chen. Paths on windows between two ages at which no launch falls, for L:mix-bins. Then it
does not matter whether an end belongs to the window, and the paths are those of the scores.
Book, Chapter 19.
-/
module

public import TetrominoDeposition.Mix.Ordinary.Parts
public import TetrominoDeposition.Mix.Bins.Tilts
public import TetrominoDeposition.Mix.Bins.Picks
import TetrominoDeposition.Cell.QuietCut

@[expose] public section

open MeasureTheory Set

noncomputable section

namespace TetrominoDeposition.Mix.Bins

open Ages Graphical Cell PathMotion
open Ages (Diagram)
open Ordinary (Trail Full trail_iff_route piece_iff)
open Shells.Dual (phi)
open PathCost (pieceRecord)

/-- A walk does not see times without a launch. -/
lemma trail_quiet {n : Counts} {b : Marks} {x y q : ℤ} {w : Set Time} {cs : List ℤ}
    (k : Trail n b x w cs y q) : ∀ {w' : Set Time}, (∀ (u : Time) (a : ℤ), ring n a u →
      (u ∈ w ↔ u ∈ w')) → Trail n b x w' cs y q := by
  induction k with
  | stop no =>
    intro w' h
    refine .stop fun u hu hc => ?_
    obtain ⟨a, g, hf, -⟩ := id hc
    exact no u ((h u a hf.1).2 hu) hc
  | step hu fire hit last read tail ih =>
    intro w' h
    refine .step ((h _ _ fire.1).1 hu) fire hit (fun v hv hc => ?_) read (ih fun v a hr => ?_)
    · obtain ⟨a, g, hf, -⟩ := id hc
      exact last v ((h v a hf.1).2 hv) hc
    · exact and_congr (h v a hr) Iff.rfl

variable {S : Type*} [MeasurableSpace S] {X : Diagram S} {ω : S} {e f : ℝ} {w : Set Time}
  {x y q : ℤ}

lemma full_Ioc (s t : Time) : Full s (Ioc s t) := fun _ hu => by
  ext v
  exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.le.trans hu.2⟩, h.2⟩⟩

/-- Between two ages without a launch all windows have the paths of the scores. -/
lemma piece_iff_runs (hw : Between X e f w) (he : ∀ a, ¬ring (X.N ω) a (X.physical e))
    (hf : ∀ a, ¬ring (X.N ω) a (X.physical f)) :
    (∃ V, pieceOn X e w x y q V ω) ↔ ∃ cs, runs X ω e f cs y x q := by
  have hr (u : Time) (a : ℤ) (h : ring (X.N ω) a u) :
      u ∈ w ↔ u ∈ Ioc (X.physical e) (X.physical f) := by
    have h1 : u ≠ X.physical e := fun k => he a (k ▸ h)
    have h2 : u ≠ X.physical f := fun k => hf a (k ▸ h)
    exact ⟨fun k => ⟨(hw.2 k).1.lt_of_ne h1.symm, (hw.2 k).2⟩,
      fun k => hw.1 ⟨k.1, k.2.lt_of_ne h2⟩⟩
  constructor
  · rintro ⟨V, h⟩
    obtain ⟨cs, k, -⟩ := (piece_iff hw).1 h
    exact ⟨cs, (trail_iff_route (full_Ioc _ _)).1 (trail_quiet k hr)⟩
  · rintro ⟨cs, h⟩
    exact ⟨_, (piece_iff hw).2 ⟨cs, trail_quiet ((trail_iff_route (full_Ioc _ _)).2 h)
      fun u a k => (hr u a k).symm, rfl⟩⟩

/-- The tilted value of the pick is the centred score, at every output and every age. -/
lemma pick_score {ω : S} (hn : good (X.N ω)) (hd : exactDepth (X.N ω)) (e h u : ℝ) (a : ℤ) :
    u * (tiltPick X h u a (pieceRecord X e h ω)).2 -
        pickCost X h u (tiltPick X h u a (pieceRecord X e h ω)) =
      X.score e h u a ω - h * X.speed 0 := by
  have h2 : X.score e h u a ω =
      X.d * (tiltPick X h u a (pieceRecord X e h ω)).1 - X.drift * h := by
    rw [tiltPick_piece hn hd]
    rfl
  rw [h2]
  unfold pickCost
  ring

/-- Each path pays at least its tilted displacement less the score. -/
lemma path_pays {ω : S} (hn : good (X.N ω)) (hd : exactDepth (X.N ω)) {e h : ℝ} (he : 0 ≤ e)
    (hh : 0 ≤ h) (u : ℝ) {a x q : ℤ} {cs : List ℤ} (hq : runs X ω e (e+h) cs x a q) :
    u * ((x:ℝ) - a) - pathCost X h q ≤ X.score e h u a ω - h * X.speed 0 := by
  rw [← pick_score hn hd]
  exact tiltPick_best hn hd he hh u hq

namespace Slopes

variable {r A Q P₀ : ℝ}

/-- φ is even. -/
lemma phi_neg (h : Slopes X r A Q P₀) {x : ℝ} (hx : |x| ≤ Q) :
    r * phi X.speed (-x * A ^ 2 / r) ≤ r * phi X.speed (x * A ^ 2 / r) := by
  have hA := h.A_pos
  refine (h.phi_le (B := r * phi X.speed (x * A ^ 2 / r) / A) fun p => ?_).trans
    (le_of_eq (div_mul_cancel₀ _ hA.ne'))
  rw [le_div_iff₀ hA]
  have h1 := h.le_phi hx (-p)
  rw [gain_neg] at h1
  rwa [mul_neg, ← neg_mul]

end Slopes

end TetrominoDeposition.Mix.Bins
