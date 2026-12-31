/-
Le Chen. I5. Book, Chapter 20. Adapted from SQ1 Q7, Sh/Contacts/ ReadyEarn, ReadyMenu.
-/
module

public import TetrominoDeposition.Sh.UprightContacts.Core.PaidMark
public import TetrominoDeposition.Sh.UprightContacts.Core.SuccessRates
public import TetrominoDeposition.Sh.UprightContacts.Core.GridPolynomial

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

section
open MeasureTheory Set
open scoped ENNReal

namespace TetrominoDeposition.Sh.Upright.IntegerContacts

open Graphical Shells
open Anchor (pre)
open BarTest (band)
open Cell (fieldOf)
open Cell.Competition (countsOf)
open Cell.BoxRedraw (redraw)

variable {s R s₀ t u ℓ : Time} {i e a : ℤ} {h w v b r C : ℝ}
    {p : History} {A B : Sources}

/-- Both connection errors fit in the same one-thousandth of the gain. -/
lemma ready_error (hh : 296 ≤ h) (hw : w+1 ≤ h) (hv : 0 ≤ v) (hb : 0 < b)
    (hbig : 10^7*h ≤ b*ℓ) :
    let ε := b / 10^5 / (1+v)
    ε * ℓ ≤ 0.001 * b * ℓ ∧
    v * (ε * ℓ) + (2 * w + 2 + h) ≤ 0.001 * b * ℓ := by
  intro ε
  have he : 0 ≤ ε * ℓ := by unfold ε; positivity
  have ha : ε * ℓ + v * (ε * ℓ) = b / 10^5 * ℓ := by
    calc
      _ = (1+v) * ε * ℓ := by ring
      _ = _ := by unfold ε; rw [mul_div_cancel₀ _ (by positivity)]
  constructor <;> linarith only [hh,hw,hbig,he,ha,mul_nonneg hv he]

lemma ready_allowance (hh : 296 ≤ h) (hℓ : h ≤ (ℓ:ℝ)) (hb' : b ≤ 1/2) :
    h + 2 * max (147 * ((ℓ : ℝ) + h)) (3.001 * b * ℓ) ≤ 1000 * ℓ := by
  have hb := mul_le_mul_of_nonneg_right hb' (NNReal.coe_nonneg ℓ)
  rcases max_choice (147 * ((ℓ : ℝ) + h)) (3.001 * b * ℓ) with hmax|hmax <;>
    rw [hmax] <;> linarith only [hh,hℓ,hb]

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N : Ω → Counts} {x : Ω}

lemma Ready.earn (hready : Ready P N x u ℓ e w v b r C)
    (hp : PathMaxima) (hs : ScoreMaxima) (hc : CutLaw) (hn : good (N x))
    (hAB : Separated A B) (hst : s ≤ t) (hlo : s-R ≤ u) (ht : u+ℓ ≤ s₀)
    (hs₀ : s₀ ≤ s) (hgap : (s:ℝ) - s₀ ≤ h) (hlR : ℓ ≤ R) (hh : 296 ≤ h)
    (hℓ : h ≤ (ℓ:ℝ)) (hw : w+1 ≤ h) (hv : 0 ≤ v) (hb : 0 < b) (hb' : b ≤ 1/2)
    (hbig : 10^7*h ≤ b*ℓ) (H : RegularWindow (N x) s R i (400*R) h)
    (mobile : ∃ z ∈ Ioc s₀ s, ring (N x) (i+1) z)
    (hop : opposite (priced (N x) t s A B a i) (priced (N x) t s A B a (i+1)))
    (tests : ∀ y : ℤ, total (N x) t s A B a y ≤ total (N x) t s A B a i + (h : WithBot ℝ) ∧
      total (N x) t s A B a y ≤ total (N x) t s A B a (i+1) + (h : WithBot ℝ))
    (hpath : path (N x) (pre s₀) (pre 0) p) (hstart : p.start = i)
    (hpay : pay p = continuation (N x) s₀ i) (hsite : p.site (pre (u+ℓ)) = e)
    (he : |(e:ℝ)-i| ≤ 300*R) (k : ℕ) :
    ENNReal.ofReal (Real.exp (-(1.2 * ℓ * r))) ≤
      P {y | weight (N x) t A B a h k s ≤
        charge (countsOf (redraw (band e w) u (u+ℓ) (fieldOf (N x) full)
          (fieldOf (N y) full))) t A B a ⌈4*b*ℓ⌉₊ R k (1000*ℓ) (s : ℝ)} := by
  have hR : h ≤ (R:ℝ) := hℓ.trans (by exact_mod_cast hlR)
  have hu : u ≤ s₀ := le_self_add.trans ht
  have h0 : 0 < s := by
    obtain ⟨_,hmem,_⟩ := mobile
    exact lt_of_le_of_lt bot_le (hmem.1.trans_le hmem.2)
  have hR' : (s:ℝ) - R ≤ u :=
    sub_le_iff_le_add.mpr (by exact_mod_cast tsub_le_iff_right.mp hlo)
  obtain ⟨ho₀,ho₁⟩ := H.old hh hR (hlo.trans hu) hs₀ hgap
  let E (n : Counts) : Prop := weight (N x) t A B a h k s ≤
    charge n t A B a ⌈4*b*ℓ⌉₊ R k (1000*ℓ) (s : ℝ)
  apply hready.1 E
  intro n hg hch hret hd hf
  have ctrl : Control n (N x) u ℓ e w v b h (b/10^5/(1+v)) C :=
    ⟨hch,hv,by linarith only [hh,hbig],ready_error hh hw hv hb hbig,hready.2.1,
     H.band_space hR hlo (ht.trans hs₀) hw he,hf,hd⟩
  exact ctrl.earn (L := 300) (D := 147) hp hs hc hg hn h0 hst hAB
    (by linarith only [hh,hbig]) hR' (Nat.le_ceil _) ht (by norm_num)
    (by linarith only [hh,hbig]) mobile hop ho₀ ho₁ tests hpath hstart hpay hsite hready.2.2
    (H.local_space hlo (hu.trans hs₀) hlR hb' he) hret (by norm_num)
    (by linarith only [hh]) (H.waiting hR hlo (ht.trans hs₀) hw he)
    (ready_allowance hh hℓ hb') k

end TetrominoDeposition.Sh.Upright.IntegerContacts

end

section
open MeasureTheory Set
open scoped ENNReal

namespace TetrominoDeposition.Sh.Upright.IntegerContacts

open Graphical
open Anchor (pre)
open BarTest (band)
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

end TetrominoDeposition.Sh.Upright.IntegerContacts

end
