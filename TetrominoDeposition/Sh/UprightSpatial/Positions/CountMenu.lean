/-
Le Chen. I8a. Book, Chapter 20. Adapted from SQ1 Q9a, Sh/Spatial/CountMenu.lean.
-/
module

public import TetrominoDeposition.Sh.UprightSpatial.Positions.CountDraw

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal

namespace TetrominoDeposition.Sh.UprightSpatial.Positions

open Upright
open Upright.Spatial (sites count)
open Graphical

universe u

variable {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {N : Ω → Counts} {t r : Time}

open Cell (ClockField fieldOf clocksOf clocks_meas)
open Cell.BoxRedraw (redraw redraw_meas)
open Cell.Competition (countsOf countsOf_field countsOf_meas redraw_lintegral)
open Cell.FixedCount (budget charge)
open BarTest (band)
variable {W : Counts → ℤ} {h a : ℝ} {d j : ℕ} {i : ℤ}

open IntegerContacts (RegularWindow Ready blockEnd blockEnd_anti blockEnd_top)

variable {S R ℓ : Time} {m : ℕ} {b w V ρ C : ℝ}

abbrev Options (m : ℕ) (R : Time) := Fin m × Fin (2*⌈300*(R:ℝ)⌉₊+1)

def centre (m : ℕ) (R : Time) (i : ℤ) (q : Options m R) : ℤ :=
  i + q.2.val - (⌈300*(R:ℝ)⌉₊:ℤ)

def start (S ℓ : Time) (h : ℝ) (q : ℕ) := blockEnd (S-h.toNNReal) ℓ (q+1)

omit [IsProbabilityMeasure μ] in
lemma menu (hp : PathMaxima) (hs : ScoreMaxima) {x : Ω} (hn : good (N x))
    (hW : ∀ n, good n → W n ∈ sites n t r 0)
    (hR : R = h.toNNReal + (m:Time)*ℓ) (hS : S = t-r+R) (ht : S ≤ t)
    (hh : 296 ≤ h) (hℓ : h ≤ (ℓ:ℝ)) (hw : w+1 ≤ h)
    (hv : 0 ≤ V) (hb : 0 < b) (hb' : b ≤ 1/2) (hbig : 10^7*h ≤ b*ℓ)
    (ha : h + 3.001*b*ℓ ≤ a) (hd : 2*⌈700*(R:ℝ)⌉₊ + 1 ≤ d)
    (H : RegularWindow (N x) S R i (400*R) h)
    (hready : ∃ q : ℕ, q < m ∧ ∀ z : ℤ, |(z:ℝ)-i| ≤ 300*R →
      Ready μ N x (start S ℓ h q) ℓ z w V b ρ C)
    (hi : i ∈ sites (N x) t r h) :
    ∃ q : Options m R, ENNReal.ofReal (Real.exp (-(1.2 * ℓ * ρ))) ≤
      μ {y | paysAt W t r a d i (count (N x) t r h)
        (countsOf (redraw (band (centre m R i q) w) (start S ℓ h q.1) (start S ℓ h q.1+ℓ)
          (fieldOf (N x) full) (fieldOf (N y) full)))} := by
  obtain ⟨q,hq,hready⟩ := hready
  have hRs : R ≤ S := hS.symm ▸ le_add_self
  have hms : (m:Time)*ℓ ≤ S-h.toNNReal := le_tsub_of_add_le_left (hR.symm.trans_le hRs)
  have hlR : ℓ ≤ R := by
    rw [hR]
    have hm : (1:Time) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
    exact (le_mul_of_one_le_left (bot_le : 0 ≤ ℓ) hm).trans le_add_self
  have he : S-R = t-r := by rw [hS,add_tsub_cancel_right]
  have hlo : t-r ≤ start S ℓ h q := by
    rw [← he,hR,← tsub_tsub]
    exact blockEnd_anti (S-h.toNNReal) ℓ hq
  have htop : start S ℓ h q + ℓ ≤ S :=
    (blockEnd_top hms hq).trans_le (tsub_le_self.trans tsub_le_self)
  obtain ⟨z,hz,p,hp',h0,hf,hl⟩ := counted_prefix H hp hs hn
    (hℓ.trans (by exact_mod_cast hlR)) he.le (hlo.trans le_self_add) htop ht hi
  obtain ⟨e,he'⟩ := IntegerContacts.DrawMenu.offset (D := ⌈300*(R:ℝ)⌉₊)
    (i := i) (z := z) (by exact_mod_cast hz.trans (Nat.le_ceil _))
  refine ⟨(⟨q,hq⟩,e),?_⟩
  rw [show centre m R i (⟨q,hq⟩,e) = z from he']
  exact gain_at_prefix hp hs hn (hready z hz) he.le hlo htop ht hℓ hlR hh hw hv hb hb'
    hbig H hz hp' h0 hf hl hW ha hd

end TetrominoDeposition.Sh.UprightSpatial.Positions
