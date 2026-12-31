/-
Le Chen. T:sh-order, I12e. Splicing on either face of each window. Uses
Exchange.WindowsTransfer. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.UprightWindowsTarget
public import TetrominoDeposition.Exchange.WindowsTransfer

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Classical

namespace TetrominoDeposition.Sh.Upright.Windows

open Shells
open Exchange (System sixOptions)

open Exchange.Windows (transfer layer_before layer_some required_early required_late add_undo)

variable {s s' : System} {V : Pair} {L H : ℝ} {A : Bool → ℝ}
  {p : History} {X : Cell.AxisZ} {o : ZeroOption} {a b : Layer} {t : ℝ}

lemma pay_join (p q : History) : pay (p.join q) = pay p + pay q := by
  simp [pay,Bar.historyReward,History.join,add_div]

lemma earlier (h : time a < time b) : a ≤ b := Prod.Lex.le_iff.mpr (.inl h)

lemma entry_iff (ha : IsLayer none a) (h : time a < 0) :
    p.Across X o (before t) a ↔ p.Across X none (before t) a := by
  have k : time a / 2 < 0 := by linarith
  have l : a ≤ before (time a/2) := earlier (show time a < time a/2 by linarith)
  constructor
  · rintro ⟨hv,h₁,h₂⟩
    refine ⟨transfer hv (h₁ ▸ layer_before _ _) (h₂ ▸ ha) ?_,h₁,h₂⟩
    exact fun _ _ _ _ hb => required_early k ((h₂ ▸ hb).trans l)
  · rintro ⟨hv,h₁,h₂⟩
    refine ⟨transfer hv (h₁ ▸ layer_before _ _) (h₂ ▸ layer_some _ ha) ?_,h₁,h₂⟩
    exact fun _ _ _ _ hb => (required_early k ((h₂ ▸ hb).trans l)).symm

lemma exit_iff (hb : IsLayer none b) (h : 0 < time b) :
    p.Across X o b (before t) ↔ p.Across X none b (before t) := by
  have k := half_pos h
  have l : before (time b/2) ≤ b := earlier (show time b/2 < time b by linarith)
  constructor
  · rintro ⟨hv,h₁,h₂⟩
    refine ⟨transfer hv (h₁ ▸ hb) (h₂ ▸ layer_before _ _) ?_,h₁,h₂⟩
    exact fun _ _ _ ha _ => required_late k (l.trans (h₁ ▸ ha))
  · rintro ⟨hv,h₁,h₂⟩
    refine ⟨transfer hv (h₁ ▸ layer_some _ hb) (h₂ ▸ layer_before _ _) ?_,h₁,h₂⟩
    exact fun _ _ _ ha _ => (required_late k (l.trans (h₁ ▸ ha))).symm

def Align (X Y : Set ℝ) (c : ℝ) : Prop :=
  ∃ r : WithBot ℝ, Best X r ∧ Best Y (r + (c : WithBot ℝ))

lemma Align.symm {X Y : Set ℝ} {c : ℝ} (h : Align X Y c) : Align Y X (-c) := by
  obtain ⟨r,hx,hy⟩ := h
  exact ⟨_,hy,by rwa [← add_undo (x := r) (a := c) rfl]⟩

lemma Align.partner {X Y : Set ℝ} {c x : ℝ} (h : Align X Y c) (hx : x ∈ X) :
    ∃ y ∈ Y, x+c ≤ y := by
  obtain ⟨r,hr,hy⟩ := h
  rcases hr with ⟨he,_⟩ | ⟨r',hr',rfl⟩
  · exact (he ▸ hx : x ∈ (∅ : Set ℝ)).elim
  rw [← WithBot.coe_add] at hy
  rcases hy with ⟨_,bot⟩ | ⟨y,hy,h⟩
  · exact (WithBot.coe_ne_bot bot).elim
  rw [WithBot.coe_eq_coe] at h
  exact ⟨y,hy.1,(add_le_add_left (hr'.2 hx) c).trans_eq h⟩

structure Match (s s' : System) (V : Pair) (L : ℝ) (A : Bool → ℝ) (H : ℝ) : Prop where
  good : Admissible s
  good' : Admissible s'
  pos : 0 < L
  fits : Fits V s
  fits' : Fits V s'
  catches : Catches V s L
  catches' : Catches V s' L
  clocks : Agree V s s'
  entry : ∀ J, ∀ i ∈ V.first, Align (arrivals s V.a J i) (arrivals s' V.a J i) (A J)
  exit : ∀ i ∈ V.second, Align (continuations s V.b i) (continuations s' V.b i) H

lemma Match.symm (h : Match s s' V L A H) : Match s' s V L (fun J => -A J) (-H) where
  good := h.good'
  good' := h.good
  pos := h.pos
  fits := h.fits'
  fits' := h.fits
  catches := h.catches'
  catches' := h.catches
  clocks := fun t i e ha hb hc => (h.clocks t i e ha hb hc).symm
  entry := fun J i hi => (h.entry J i hi).symm
  exit := fun i hi => (h.exit i hi).symm

end TetrominoDeposition.Sh.Upright.Windows
