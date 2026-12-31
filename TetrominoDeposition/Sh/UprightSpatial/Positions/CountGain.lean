/-
Le Chen. I8a. Book, Chapter 20. Adapted from SQ1 Q9a, Sh/Spatial/CountGain.lean.
-/
module

public import TetrominoDeposition.Sh.UprightSpatial.Positions.CountWindow

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory Set
open scoped Classical ENNReal

namespace TetrominoDeposition.Sh.UprightSpatial.Positions

open Upright
open Upright.Spatial (sites count)
open Graphical Shells
open Anchor (pre post)
open BarTest (free band)
open IntegerContacts (Change)

variable {n m : Counts} {t r s u v y ℓ : Time} {w h : ℝ} {i z k : ℤ}
  {p : History} {K : ℕ}

open IntegerContacts (RegularWindow Ready Control continuation continuation_path
  pay_add_continuation_le ready_error)
open Cell (fieldOf)
open Cell.BoxRedraw (redraw)
open Cell.Competition (countsOf)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N : Ω → Counts} {x : Ω}
  {S R : Time} {b V ρ C a : ℝ} {d : ℕ}

def paysAt (W : Counts → ℤ) (t r : Time) (a : ℝ) (d : ℕ) (i : ℤ) (k : ℕ)
    (m : Counts) : Prop :=
  |i-W m| ≤ (d:ℤ) ∧ k ≤ count m t r a + d

lemma gain_at_prefix (hp : PathMaxima) (hs : ScoreMaxima)
    (hn : good (N x)) (hready : Ready P N x u ℓ z w V b ρ C)
    (hlo : S-R ≤ t-r) (hsu : t-r ≤ u) (htop : u+ℓ ≤ S) (ht : S ≤ t)
    (hℓ : h ≤ (ℓ:ℝ)) (hlR : ℓ ≤ R) (hh : 296 ≤ h) (hw : w+1 ≤ h) (hv : 0 ≤ V)
    (hb : 0 < b) (hb' : b ≤ 1/2) (hbig : 10^7*h ≤ b*ℓ)
    (H : RegularWindow (N x) S R i (400*R) h)
    (he : |(z:ℝ)-i| ≤ 300*R) (hq : path (N x) (pre t) (pre (u+ℓ)) p)
    (h0 : p.start = 0) (hf : p.finish = z)
    (hl : continuation (N x) t 0 - h ≤ pay p + continuation (N x) (u+ℓ) z)
    {W : Counts → ℤ} (hW : ∀ m, good m → W m ∈ sites m t r 0)
    (ha : h + 3.001*b*ℓ ≤ a) (hd : 2*⌈700*(R:ℝ)⌉₊ + 1 ≤ d) :
    ENNReal.ofReal (Real.exp (-(1.2 * ℓ * ρ))) ≤
      P {y | paysAt W t r a d i (count (N x) t r h)
        (countsOf (redraw (band z w) u (u+ℓ) (fieldOf (N x) full) (fieldOf (N y) full)))} := by
  have hR : h ≤ (R:ℝ) := hℓ.trans (by exact_mod_cast hlR)
  have hlow := hlo.trans hsu
  obtain ⟨q,hpath,hstart,hpay⟩ := continuation_path hp hs hn (u+ℓ) z
  have hsite : q.site (pre (u+ℓ)) = z := by
    rw [← hpath.2.1,CuttingPlanarity.site_initial hpath.1,hstart]
  apply hready.1 (paysAt W t r a d i (count (N x) t r h))
  intro m hm ch hret htwo hone
  have ctrl : Control m (N x) u ℓ z w V b h (b/10^5/(1+V)) C :=
    ⟨ch,hv,by linarith only [hh,hbig],ready_error hh hw hv hb hbig,hready.2.1,
      H.band_space hR hlow htop hw he,hone,htwo⟩
  have hraise := ch.raise (L := 0) hp hs hm hn le_rfl hpath hstart hpay hsite hready.2.2
    (H.local_space hlow (le_self_add.trans htop) hlR hb' he) hret (by linarith only [hh])
    le_rfl (by linarith only [hh,hbig]) ctrl.scale
  have ht' := pay_add_continuation_le hp hs hm
    (ch.prefix_unchanged hm.1 hn.1 le_rfl (htop.trans ht) hq)
  rw [h0,hf] at ht'
  have hg : continuation (N x) t 0 < continuation m t 0 := by
    linarith only [hl,hraise,ht',ctrl.scale]
  have hu : continuation m t 0 ≤ continuation (N x) t 0 + (a-h) :=
    (ctrl.upper hp hs hm hn t 0).trans (by linarith only [ha])
  obtain ⟨near,cap⟩ := compare_counts hp hs hn hm ch hsu
    (window_confined H hn hR hlo hsu htop hw he) hg hu (hW _ hm)
  refine ⟨?_,cap.trans (Nat.add_le_add_left hd _)⟩
  rw [abs_sub_comm]
  have hdi : ⌈700*(R:ℝ)⌉₊ ≤ d := by omega
  exact_mod_cast near.trans ((Nat.le_ceil _).trans (Nat.cast_le.mpr hdi))

end TetrominoDeposition.Sh.UprightSpatial.Positions
