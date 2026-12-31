/- Le Chen. V.3. Loss at fixed endpoints certifies membership in the midpoint set. Book,
Chapters 16 and 20. Adapted from Shells.Interior for the square decision reward. -/
module

public import TetrominoDeposition.Sh.AnchorClose.Cuts
public import TetrominoDeposition.Sh.AnchorClose.Points
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Set Function Filter
open scoped ENNReal NNReal

namespace TetrominoDeposition.Sh.SquareClose
open Shells Shells.Interior
open Cell (AxisZ Tag)
open Shells.Diameter (panel slab)
open Shells.Variables (Scales)

variable {a t v w y b : ℝ} {X : AxisZ} {p q : History}

def Best (a t : ℝ) (X : AxisZ) (p q : History) : Prop :=
  panel a t X q ∧ sameEnds p q ∧
    ∀ r, panel a t X r → sameEnds p r → Anchor.pay r ≤ Anchor.pay q

lemma best_exists (hs : FiniteSearch X) (hp : panel a t X p) :
    ∃ q, Best a t X p q := by
  let U := {q | panel a t X q ∧ sameEnds p q}
  have hf : U.Finite := (hs none (before a) (before (a+t)) p.start).subset
    fun q hq => ⟨hq.1,hq.2.1⟩
  obtain ⟨q,hu,hm⟩ := hf.toFinset.exists_max_image Anchor.pay
    ⟨p,hf.mem_toFinset.mpr ⟨hp,rfl,rfl⟩⟩
  simp only [Set.Finite.mem_toFinset] at hu hm
  exact ⟨q,hu.1,hu.2,fun r h h' => hm r ⟨h,h'⟩⟩

lemma panel_loss (hp : panel a t X p) (hq : panel a t X q) (v : ℝ) :
    Refill.cost v p - Refill.cost v q = Anchor.pay q - Anchor.pay p := by
  rw [Refill.cost,Refill.cost,History.duration,History.duration,hp.2.1,hp.2.2,hq.2.1,hq.2.2]
  ring

lemma Best.nonneg (h : Best a t X p q) (hp : panel a t X p) (v : ℝ) :
    0 ≤ Refill.cost v p - Refill.cost v q := by
  rw [panel_loss hp h.1]
  exact sub_nonneg.mpr (h.2.2 p hp ⟨rfl,rfl⟩)

lemma Best.mid (h : Best a t X p q) (hp : panel a t X p)
    (hc : Cutting X) (ht : 0 < t) (hz : ∀ z, ¬ Launch X (a+t) z)
    (hs : p.start ∈ siteWindow y w) (he : p.finish ∈ siteWindow y w)
    (hb : Refill.cost v p - Refill.cost v q ≤ b) :
    p.site (middle a t) ∈ Points a t y w b X := by
  obtain ⟨hp',hf⟩ := shut_panel hz hp
  refine ⟨shut p (a+t),hp',?_,hs,hf.symm ▸ he,rfl⟩
  intro r hr hr₁ hr₂
  obtain ⟨hr',hs',he',hw,_⟩ := trim (v := v) hc ht hz hr
  have hu := h.2.2 _ hr' ⟨hs'.trans hr₁,he'.trans (hr₂.trans hf)⟩
  rw [hw] at hu
  rw [panel_loss hp h.1] at hb
  exact hu.trans (sub_le_iff_le_add'.mp hb)

end TetrominoDeposition.Sh.SquareClose
