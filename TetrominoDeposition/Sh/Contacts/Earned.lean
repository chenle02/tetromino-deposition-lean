/-
Le Chen. T:sh-order. Gain at a suitable slab and payment of the marked weight.
Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.Contacts.PaidMark
public import TetrominoDeposition.Sh.Contacts.Typical
public import TetrominoDeposition.Sh.Contacts.Mobile

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set
open scoped ENNReal

namespace TetrominoDeposition.Sh.Contacts

open Graphical

open Shells
open Anchor (path pre pay)
open AnchorTest (band segmentFailure returns)
variable {n m : Counts} {t s t₀ u ℓ : Time} {i a k : ℤ} {w v b h ε C D R X L : ℝ}
    {A B : Sources} {p : History}

/-- Inserting a fast return increases the score at the common site.
The ordinary winner is tested at its actual starting point in the slab. -/
lemma Change.raise (ch : Change n m u (u+ℓ) i w)
    (hp : PathMaxima) (hs : ScoreMaxima) (hn : good n) (hm : good m) (ht : u+ℓ ≤ t₀)
    (hpath : path m (pre t₀) (pre 0) p) (hstart : p.start = k)
    (hpay : pay p = continuation m t₀ k) (hsite : p.site (pre (u+ℓ)) = i)
    (hseg : ¬ segmentFailure m v (u+ℓ) ℓ i (b / 10^5))
    (localSpace : ∀ j : ℤ, |(j : ℝ) - i| ≤ b / 10^5 * ℓ →
      continuation m u j ≤ continuation m u i + (|(j : ℝ) - i| + h))
    (hret : returns n u ℓ i w ((v+b) * ℓ))
    (hh : 0 ≤ h) (hL : 0 ≤ L) (hl : 10000 * (L*h + h) ≤ b * ℓ) (hb : 0 < b * ℓ) :
    continuation m t₀ k + (h+0.999*b*ℓ+L*h) ≤ continuation n t₀ k := by
  obtain ⟨he,hj⟩ := gainPiece_typical hp hs hm ht hpath hstart hpay hsite hseg
  have ha := continuation_gain hp hs hn hm ch ht hpath hstart hpay hsite he
    (h := h) ((localSpace _ hj).trans (by linarith only [hj])) hret
  linarith only [ha,hh,hl,hb,mul_nonneg hL hh]

/-- One ordinary contact at physical s obtains a mark at the same price.
The selected slab is contained in the part of the field left to read. -/
lemma Control.earn (H : Control n m u ℓ i w v b h ε C)
    (hp : PathMaxima) (hs : ScoreMaxima) (hc : CutLaw) (hn : good n) (hm : good m)
    (hs0 : 0 < s) (hst : s ≤ t) (hAB : Separated A B)
    (hl : 1000 ≤ b * ℓ) (hr : (s : ℝ) - R ≤ u) {J : ℕ} (hJ : 4 * b * ℓ ≤ J)
    (ht : u+ℓ ≤ t₀) (hL : 0 ≤ L) (budget : 10000 * (L*h + h) ≤ b * ℓ)
    (mobile : ∃ r ∈ Ioc t₀ s, ring m (k+1) r)
    (hop : opposite (priced m t s A B a k) (priced m t s A B a (k+1)))
    (old₀ : continuation m s k ≤ continuation m t₀ k + L*h)
    (old₁ : continuation m s (k+1) ≤ continuation m t₀ k + L*h)
    (tests : ∀ j, total m t s A B a j ≤ total m t s A B a k + (h : WithBot ℝ) ∧
      total m t s A B a j ≤ total m t s A B a (k+1) + (h : WithBot ℝ))
    (hpath : path m (pre t₀) (pre 0) p) (hstart : p.start = k)
    (hpay : pay p = continuation m t₀ k) (hsite : p.site (pre (u+ℓ)) = i)
    (hseg : ¬ segmentFailure m v (u+ℓ) ℓ i (b / 10^5))
    (localSpace : ∀ j : ℤ, |(j : ℝ) - i| ≤ b / 10^5 * ℓ →
      continuation m u j ≤ continuation m u i + (|(j : ℝ) - i| + h))
    (hret : returns n u ℓ i w ((v+b) * ℓ))
    (hD : 0 ≤ D) (hh : 0 ≤ h)
    (wait : ∀ x : Time, u ≤ x → x ≤ u + ℓ → ∀ z ∈ band i w,
      continuation m x z ≤ continuation m u z + D * ((ℓ : ℝ) + h))
    (hX : h + 2 * max (D * ((ℓ : ℝ) + h)) (3.001 * b * ℓ) ≤ X) (j : ℕ) :
    weight m t A B a h j s ≤ charge n t A B a J R j X s := by
  obtain ⟨r,hr',hmob⟩ := mobile
  have e : SamePrefix m n t₀ t := fun y hy z =>
    Classical.byContradiction fun hne => hy.1.not_ge ((H.change.symm y z hne).1.2.trans ht)
  have e' := e.sub (hr'.1.le.trans hr'.2) (le_refl t)
  refine H.paid hp hs hc hn hm hs0 hst hAB hl hr hJ ?_ e' hD hh wait hX j
  have hg := H.change.raise hp hs hn hm ht hpath hstart hpay hsite hseg localSpace hret
    hh hL budget H.scale
  have hcont : Contact m t s A B a h := ⟨k,hop,tests⟩
  refine hcont.mobile hp hs hm hn hst hAB e' (t₀ := t₀) (C := L) ?_
  intro z hz
  have hzk := (arrivalMonge hp hm hst hAB).opposite_unique hz hop
  subst z
  exact ⟨⟨r,hr',(e r ⟨hr'.1,hr'.2.trans hst⟩ _).mp hmob⟩,old₀,old₁,hg⟩

end TetrominoDeposition.Sh.Contacts
