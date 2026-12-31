/-
Le Chen. I8b. Book, Chapter 20. Adapted from SQ1 Q9, Sh/Spatial/Pair/FarMenu.lean.
-/
module
public import TetrominoDeposition.Sh.UprightSpatial.Moments.Parts

public import TetrominoDeposition.Sh.UprightSpatial.Moments.Pair.FarLocal
public import TetrominoDeposition.Sh.UprightSpatial.Moments.Pair.FarValue
public import TetrominoDeposition.Sh.UprightSpatial.Positions.CountMenu

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory Set
open scoped ENNReal

namespace TetrominoDeposition.Sh.UprightSpatial.Moments.PairBound

open Upright
open Upright.Spatial (sites count)
open Positions
open Graphical
open Anchor (pre)
open BarTest (band)
open Cell (fieldOf)
open Cell.BoxRedraw (redraw)
open Cell.Competition (countsOf)
open IntegerContacts (Control RegularWindow Ready SamePrefix blockEnd_anti blockEnd_top
  continuation continuation_path ready_error)

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {N : Ω → Counts}
  {s t R ℓ : Time} {m n d : ℕ} {a i k : ℤ} {h w V b ρ C A : ℝ}
  {W : Counts → ℤ}

lemma far_menu (hp : PathMaxima) (hs : ScoreMaxima) {x : Ω} (hn : good (N x))
    (hst : s ≤ t)
    (hW : ∀ y, good y → total y t s n a (W y) = ↑(optimum y t n a))
    (hR : R = h.toNNReal + (m:Time)*ℓ) (hRs : R ≤ s)
    (hh : 296 ≤ h) (hℓ : h ≤ (ℓ:ℝ)) (hw : w+1 ≤ h)
    (hv : 0 ≤ V) (hb : 0 < b) (hb' : b ≤ 1/2) (hbig : 10^7*h ≤ b*ℓ)
    (ha : h + 3.001*b*ℓ ≤ A) (hd : 2*⌈700*(R:ℝ)⌉₊ + 1 ≤ d)
    (H : RegularWindow (N x) s R i (400*R) h)
    (hready : ∃ q : ℕ, q < m ∧ ∀ z : ℤ, |(z:ℝ)-i| ≤ 300*R →
      Ready μ N x (start s ℓ h q) ℓ z w V b ρ C)
    (hi : Gains.atSite (N x) t s n a h i) (hfar : (d : ℤ) < |i-k|)
    (hop : IntegerContacts.opposite (arrival (N x) t s n a k) (arrival (N x) t s n a (k+1)))
    (hboth : ∀ j, total (N x) t s n a j ≤ total (N x) t s n a k + (h : WithBot ℝ) ∧
      total (N x) t s n a j ≤ total (N x) t s n a (k+1) + (h : WithBot ℝ)) :
    ∃ q : Options m R, ENNReal.ofReal (Real.exp (-(1.2 * ℓ * ρ))) ≤
      μ {y |
        let Y := countsOf (redraw (band (centre m R i q) w) (start s ℓ h q.1)
          (start s ℓ h q.1+ℓ) (fieldOf (N x) full) (fieldOf (N y) full))
        contact Y t s n a A ∧ |i-W Y| ≤ (d:ℤ)} := by
  obtain ⟨q,hq,hready⟩ := hready
  have hms : (m:Time)*ℓ ≤ s-h.toNNReal := le_tsub_of_add_le_left (hR.symm.trans_le hRs)
  have hlR : ℓ ≤ R := by
    rw [hR]
    have hm : (1:Time) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
    exact (le_mul_of_one_le_left (bot_le : 0 ≤ ℓ) hm).trans le_add_self
  have hR' : h ≤ (R:ℝ) := hℓ.trans (by exact_mod_cast hlR)
  have hlo : s-R ≤ start s ℓ h q := by
    rw [hR,← tsub_tsub]
    exact blockEnd_anti (s-h.toNNReal) ℓ hq
  have htop : start s ℓ h q + ℓ ≤ s :=
    (blockEnd_top hms hq).trans_le (tsub_le_self.trans tsub_le_self)
  obtain ⟨p,hpath,hstart,hpay⟩ := continuation_path hp hs hn s i
  let u := start s ℓ h q
  let z := p.site (pre (u+ℓ))
  have hz : |(z:ℝ)-i| ≤ 300*R :=
    H.centre hn hR' (hlo.trans le_self_add) htop le_rfl hpath hstart
  obtain ⟨e,he⟩ := IntegerContacts.DrawMenu.offset (D := ⌈300*(R:ℝ)⌉₊)
    (i := i) (z := z) (by exact_mod_cast hz.trans (Nat.le_ceil _))
  refine ⟨(⟨q,hq⟩,e),?_⟩
  rw [show centre m R i (⟨q,hq⟩,e) = z from he]
  have ready := hready z hz
  apply ready.1 (fun y => contact y t s n a A ∧ |i-W y| ≤ (d:ℤ))
  intro y hy ch hret htwo hone
  have ctrl : Control y (N x) u ℓ z w V b h (b/10^5/(1+V)) C :=
    ⟨ch,hv,by linarith only [hh,hbig],ready_error hh hw hv hb hbig,ready.2.1,
      H.band_space hR' hlo htop hw hz,hone,htwo⟩
  have up := ch.raise (L := 0) hp hs hy hn htop hpath hstart hpay rfl ready.2.2
    (H.local_space hlo (le_self_add.trans htop) hlR hb' hz) hret (by linarith only [hh])
    le_rfl (by linarith only [hh,hbig]) ctrl.scale
  have hg : continuation (N x) s i + h < continuation y s i := by
    linarith only [up,ctrl.scale]
  have eh : SamePrefix (N x) y s t := fun r hr j =>
    Classical.byContradiction fun he => hr.1.not_ge ((ch.symm r j he).1.2.trans htop)
  exact far_value hn hy hst eh hd ha (ctrl.upper hp hs hy hn s)
    (fun _ => far_continuation hp hs hn hy ch H hR' hlo htop hw hz)
    hg hi hfar hop hboth (hW _ hy)

end TetrominoDeposition.Sh.UprightSpatial.Moments.PairBound
