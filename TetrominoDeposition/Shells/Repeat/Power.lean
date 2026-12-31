/-
Le Chen. Proof. The k-th power on a finite graph with independent states, from k disjoint
certificates between heights. Book, Chapter 16, with L:tt-certs.
-/
module

public import TetrominoDeposition.Shells.Repeat.Exposed
public import TetrominoDeposition.Cell.CertificateClosure
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace TetrominoDeposition.Shells.Repeat.Graph

open Cell (Certificate Separate Accepts Succeeds certificateComparison)

variable {V T : Type} {M k : ℕ} {h : ℝ}

/-- The states on the first M steps, continued by a constant. -/
def field (s : T) (ξ : Fin M × V → T) (l : ℕ) (y : V) : T :=
  if hl : l < M then ξ (⟨l,hl⟩,y) else s

lemma field_eq (s : T) (ξ : Fin M × V → T) (i : Fin M × V) : field s ξ i.1 i.2 = ξ i :=
  dite_eq_left i.1.2

/-- The j-th level of the book is 4j-2, counted here from zero. -/
def level (h : ℝ) (j : ℕ) : ℝ := (4*j+2)*h

variable [LinearOrder T] (G : Graph V T) (s : T) (c : V → ℝ) (J : Set V)

/-- The source i lies in J and has height in the j-th layer. -/
def Source (h : ℝ) (ξ : Fin M × V → T) (j : ℕ) (i : Fin M × V) : Prop :=
  i.2 ∈ J ∧ G.Low (field s ξ) c (level h j + 2*h) i.1 i.2 ∧
    ¬ G.Low (field s ξ) c (level h j - h) i.1 i.2

open Classical in
def tuple (h : ℝ) (ξ : Fin M × V → T) (j : Fin k) : Certificate (fun _ : Fin M × V => T) :=
  fun i => if G.Source s c J h ξ j i then some (ξ i) else none

variable {G s c J}

lemma source_lt (hh : 0 ≤ h) {ξ : Fin M × V → T} {j l : ℕ} {i : Fin M × V} (hjl : j < l)
    (hj : G.Source s c J h ξ j i) (hl : G.Source s c J h ξ l i) : False := by
  refine hl.2.2 (hj.2.1.mono ?_)
  have : (j:ℝ) + 1 ≤ l := by exact_mod_cast hjl
  unfold level
  nlinarith

lemma tuple_separate (hh : 0 ≤ h) (ξ : Fin M × V → T) :
    Separate (tuple G s c J h ξ : Fin k → _) := by
  intro i j l hj hl
  have h1 : G.Source s c J h ξ j i := by
    by_contra h0; exact hj (ite_eq_right h0)
  have h2 : G.Source s c J h ξ l i := by
    by_contra h0; exact hl (ite_eq_right h0)
  rcases lt_trichotomy (j:ℕ) l with h3 | h3 | h3
  · exact (source_lt hh h3 h1 h2).elim
  · exact Fin.ext h3
  · exact (source_lt hh h3 h2 h1).elim

/-- On E the heights start at zero on A, exceed 4kh on B after M steps, and grow
by at most h in one step up to that level. Then E is at most as likely as k
independent failures of the confined connection at 2h. -/
theorem power [Fintype V] [Fintype T] [MeasurableSpace T] [MeasurableSingletonClass T]
    (μ : Fin M × V → Measure T) [∀ i, IsProbabilityMeasure (μ i)] {A B : Set V} (hh : 0 ≤ h)
    (E : Set (Fin M × V → T))
    (start : ∀ ξ ∈ E, ∀ y ∈ A, G.Low (field s ξ) c 0 0 y)
    (stop : ∀ ξ ∈ E, ∀ y ∈ B, ¬ G.Low (field s ξ) c (4*k*h) M y)
    (next : ∀ ξ ∈ E, ∀ m < M, ∀ y ∈ J, ∀ z ∈ J, (∃ u, G.ok u y z) → ∀ r ≤ 4*k*h,
      G.Low (field s ξ) c r m y → G.Low (field s ξ) c (r+h) (m+1) z) :
    Measure.pi μ E ≤ Measure.pi μ {ξ | ¬ G.Box (field s ξ) M A B J (2*h)} ^ k := by
  classical
  let F : Set (Fin M × V → T) := {ξ | ¬ G.Box (field s ξ) M A B J (2*h)}
  let S : Set (Fin k → Certificate (fun _ : Fin M × V => T)) := (tuple G s c J h ·) '' E
  have hS : ∀ d ∈ S, Separate d := by
    rintro _ ⟨ξ, -, rfl⟩; exact tuple_separate hh ξ
  have hF : ∀ d ∈ S, ∀ j x, Accepts false (d j) x → x ∈ F := by
    rintro _ ⟨ξ, hξ, rfl⟩ j x hx
    have hj : (j:ℝ) + 1 ≤ k := by exact_mod_cast j.2
    refine exposed (b := level h j) (t := 4*k*h) (by unfold level; positivity) hh
      (by unfold level; nlinarith) (start ξ hξ) (stop ξ hξ) (next ξ hξ) ?_
    intro m hm y hy h1 h2
    have := hx (⟨m,hm⟩,y) (ξ (⟨m,hm⟩,y)) (ite_eq_left ⟨hy,h1,h2⟩)
    simpa [field, hm] using this
  have key := (certificateComparison (Fin M × V) (Fin k) (fun _ => T) μ false S hS).2.2 F hF
  rw [Fintype.card_fin] at key
  refine le_trans (measure_mono fun ξ hξ => ?_) key
  refine ⟨_, ⟨ξ, hξ, rfl⟩, fun j i a ha => ?_⟩
  by_cases h0 : G.Source s c J h ξ j i
  · have : some (ξ i) = some a := (ite_eq_left h0).symm.trans ha
    simp [Option.some.inj this]
  · exact absurd ((ite_eq_right h0).symm.trans ha) (by simp)

end TetrominoDeposition.Shells.Repeat.Graph
