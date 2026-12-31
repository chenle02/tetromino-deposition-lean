/-
Le Chen. Choose the slab first and the cut of the old winner second. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.Contacts.ReadyEarn
public import TetrominoDeposition.Sh.Contacts.GridUnion

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set
open scoped ENNReal

namespace TetrominoDeposition.Sh.Contacts

open Graphical
open Anchor (pre)
open AnchorTest (band)
open Cell (fieldOf)
open Cell.Competition (countsOf)
open Cell.BoxRedraw (redraw)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N : Ω → Counts} {x : Ω}
    {s R s₀ t ℓ : Time} {i a : ℤ} {h w v b r C : ℝ} {A B : Sources} {m : ℕ}

/-- No measurability of the choice of index, site or winner is required.
The reward on the successful new field pays the entire weight at s. -/
lemma ready_menu (hp : PathMaxima) (hs : ScoreMaxima) (hc : CutLaw)
    (hn : good (N x)) (hAB : Separated A B) (hst : s ≤ t)
    (hs₀ : s₀ = s - h.toNNReal) (hR : R = h.toNNReal + (m:Time)*ℓ) (hRs : R < s)
    (hh : 296 ≤ h) (hℓ : h ≤ (ℓ:ℝ)) (hw : w+1 ≤ h)
    (hv : 0 ≤ v) (hb : 0 < b) (hb' : b ≤ 1/2) (hbig : 10^7*h ≤ b*ℓ)
    (H : RegularWindow (N x) s R i (400*R) h)
    (mobile : ∃ z ∈ Ioc s₀ s, ring (N x) (i+1) z)
    (hop : opposite (priced (N x) t s A B a i) (priced (N x) t s A B a (i+1)))
    (tests : ∀ y : ℤ, total (N x) t s A B a y ≤ total (N x) t s A B a i + (h : WithBot ℝ) ∧
      total (N x) t s A B a y ≤ total (N x) t s A B a (i+1) + (h : WithBot ℝ))
    (hready : ∃ q : ℕ, q < m ∧ ∀ e : ℤ, |(e:ℝ)-i| ≤ 300*R →
      Ready P N x (blockEnd s₀ ℓ (q+1)) ℓ e w v b r C) (k : ℕ) :
    ∃ (j : Fin m) (e : ℤ), |e-i| ≤ (⌈300 * (R:ℝ)⌉₊ : ℤ) ∧
      ENNReal.ofReal (Real.exp (-(1.2 * ℓ * r))) ≤
        P {y | weight (N x) t A B a h k s ≤
          charge (countsOf (redraw (band e w) (blockEnd s₀ ℓ (j.val+1)) (blockEnd s₀ ℓ j.val)
            (fieldOf (N x) full) (fieldOf (N y) full))) t A B a ⌈4*b*ℓ⌉₊ R k (1000*ℓ) (s : ℝ)} := by
  obtain ⟨q,hq,hready⟩ := hready
  have hms : (m:Time)*ℓ ≤ s₀ := by
    rw [hs₀]
    exact le_tsub_of_add_le_left (hR.symm.trans_le hRs.le)
  have hℓR : ℓ ≤ R := by
    rw [hR]
    have hm : (1:Time) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
    exact (le_mul_of_one_le_left (bot_le : 0 ≤ ℓ) hm).trans le_add_self
  have ht : s₀ ≤ s := hs₀.trans_le tsub_le_self
  have hg : (s:ℝ) - s₀ ≤ h := by
    have hh' : h.toNNReal ≤ s := le_self_add.trans (hR.symm.trans_le hRs.le)
    rw [hs₀,NNReal.coe_sub hh',Real.coe_toNNReal _ (by linarith only [hh])]
    linarith
  let u := blockEnd s₀ ℓ (q+1)
  have hlo : s-R ≤ u := by
    rw [hR, ← tsub_tsub, ← hs₀]
    exact blockEnd_anti s₀ ℓ hq
  have hu : u+ℓ ≤ s₀ := (blockEnd_top hms hq).trans_le tsub_le_self
  obtain ⟨p,hp',hi,hpay⟩ := continuation_path hp hs hn s₀ i
  let e := p.site (pre (u+ℓ))
  have he : |(e:ℝ) - i| ≤ 300*R :=
    H.centre hn (hℓ.trans (by exact_mod_cast hℓR)) (hlo.trans le_self_add) hu ht hp' hi
  refine ⟨⟨q,hq⟩,e,by exact_mod_cast he.trans (Nat.le_ceil _),?_⟩
  have hy := (hready e he).earn hp hs hc hn hAB hst hlo hu ht hg hℓR hh hℓ hw hv hb hb'
    hbig H mobile hop tests hp' hi hpay rfl he k
  simpa only [u,blockEnd_top hms hq] using hy

end TetrominoDeposition.Sh.Contacts
