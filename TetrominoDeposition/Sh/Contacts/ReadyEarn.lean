/-
Le Chen. One ready slab at one specified cut of the old winner. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.Contacts.ReadyWindow
public import TetrominoDeposition.Sh.Contacts.PerSite

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set
open scoped ENNReal

namespace TetrominoDeposition.Sh.Contacts

open Graphical Shells
open Anchor (pre path pay)
open AnchorTest (band)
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

end TetrominoDeposition.Sh.Contacts
