/-
Le Chen. I5. Book, Chapter 20. Adapted from SQ1 Q7, Sh/Contacts/ PaidMark, Earned,
ReadyWindow.
-/
module

public import TetrominoDeposition.Sh.UprightContacts.Core.UpperBest
public import TetrominoDeposition.Sh.UprightContacts.Core.Mark
public import TetrominoDeposition.Sh.UprightContacts.Core.Redraw
public import TetrominoDeposition.Sh.UprightContacts.Core.Mobile
public import TetrominoDeposition.Sh.UprightContacts.Core.ShortClock

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

section
open MeasureTheory Set
open scoped ENNReal

namespace TetrominoDeposition.Sh.Upright.IntegerContacts

open Graphical

open BarTest (band)
variable {n m : Counts} {t s u ℓ : Time} {i a : ℤ} {w v b h ε C D R X : ℝ} {A B : Sources}

lemma Control.charged (H : Control n m u ℓ i w v b h ε C)
    (hp : PathMaxima) (hs : ScoreMaxima) (hc : CutLaw) (hn : good n) (hm : good m)
    (hs0 : 0 < s) (hst : s ≤ t) (hAB : Separated A B)
    (hl : 1000 ≤ b * ℓ) (hr : (s : ℝ) - R ≤ u) {L : ℕ} (hL : 4 * b * ℓ ≤ L)
    (hsuc : Both n t s A B a (jointBest m t A B a + 0.999 * b * ℓ)) :
    (s : ℝ) ∈ chargedCuts n t A B a L R := by
  have hlo := (hsuc.le_classes hp hs hn hst hAB.1 hAB.2.1).1.trans
    (le_max_left (classBest n t A) (classBest n t B + a))
  have hhi := jointBest_le hAB (H.upper hp hs hn hm t) a
  obtain ⟨z,hz,hz',hmark⟩ := slab_marked hl hlo hhi
    (show (s : ℝ) ∈ Ioc 0 (t : ℝ) from ⟨hs0,hst⟩)
    (by rwa [Real.toNNReal_coe]) (fun r hrt hru =>
      H.no_both hp hs hc hn hm (Real.toNNReal_le_iff_le_coe.mpr hrt.2)
        (Real.toNNReal_le_iff_le_coe.mpr hru.le) hAB a) hr
  exact ⟨z,hz,by exact_mod_cast hz'.trans hL,hmark⟩

/-- The continuation bound is uniform over all sites, so all prices in
the earlier integral are covered by this same redraw. -/
lemma Control.paid (H : Control n m u ℓ i w v b h ε C)
    (hp : PathMaxima) (hs : ScoreMaxima) (hc : CutLaw) (hn : good n) (hm : good m)
    (hs0 : 0 < s) (hst : s ≤ t) (hAB : Separated A B)
    (hl : 1000 ≤ b * ℓ) (hr : (s : ℝ) - R ≤ u) {L : ℕ} (hL : 4 * b * ℓ ≤ L)
    (hsuc : Both n t s A B a (jointBest m t A B a + 0.999 * b * ℓ))
    (he : SamePrefix m n s t) (hD : 0 ≤ D) (hh : 0 ≤ h)
    (wait : ∀ x : Time, u ≤ x → x ≤ u + ℓ → ∀ z ∈ band i w,
      continuation m x z ≤ continuation m u z + D * ((ℓ : ℝ) + h))
    (hX : h + 2 * max (D * ((ℓ : ℝ) + h)) (3.001 * b * ℓ) ≤ X) (k : ℕ) :
    weight m t A B a h k s ≤ charge n t A B a L R k X s := by
  have hm' := H.charged hp hs hc hn hm hs0 hst hAB hl hr hL hsuc
  have hd (z : ℤ) : |continuation n s z - continuation m s z| ≤
      max (D * ((ℓ : ℝ) + h)) (3.001 * b * ℓ) := by
    apply abs_le.mpr
    constructor
    · refine (neg_le_neg (le_max_left _ _)).trans ?_
      linarith only [continuation_wait hp hs hn hm H.change hD hh wait s z]
    · exact (sub_le_iff_le_add'.mpr (H.upper hp hs hn hm s z)).trans (le_max_right _ _)
  unfold charge weight
  rw [indicator_of_mem hm']
  by_cases hcontact : Contact m t s A B a h
  · rw [indicator_of_mem hcontact]
    exact pow_le_pow_left₀ bot_le ((he.earlier_le hp hs hm hn hd hX A B).trans
      (earlier_le n t s A B X)) k
  · rw [indicator_of_notMem hcontact]
    exact bot_le

end TetrominoDeposition.Sh.Upright.IntegerContacts

end

section
open MeasureTheory Set
open scoped ENNReal

namespace TetrominoDeposition.Sh.Upright.IntegerContacts

open Graphical

open Shells
open Anchor (pre)
open BarTest (band segmentFailure returns)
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

end TetrominoDeposition.Sh.Upright.IntegerContacts

end

section
open Set

namespace TetrominoDeposition.Sh.Upright.IntegerContacts

open Graphical Shells
open Anchor (pre)
open BarTest (band)

namespace RegularWindow

variable {n : Counts} {s R s₀ u ℓ : Time} {i e : ℤ} {h w b : ℝ} {p : History}

lemma centre (H : RegularWindow n s R i (400*R) h)
    (hn : good n) (hR : h ≤ (R:ℝ)) (hlow : s - R ≤ u) (hut : u ≤ s₀) (ht : s₀ ≤ s)
    (hp : path n (pre s₀) (pre 0) p) (hi : p.start = i) :
    |(p.site (pre u) : ℝ) - i| ≤ 300 * R := by
  have I : pre u ∈ Icc (pre s₀) (pre 0) :=
    ⟨(Anchor.span_pre hut).2.2.1,(Anchor.span_pre (show 0 ≤ u from bot_le)).2.2.1⟩
  obtain ⟨hq,_,hfin,hstart,_⟩ := Anchor.cut_path hp (.inl rfl) I
  let q := p.restrict (pre s₀) (pre u)
  have hm := (PathProof.moves_iff (cs := q.word) (r := pay q) (x := i)
    (y := p.site (pre u)) hn hut).mpr
    ⟨q,hq,hstart.trans hi,hfin,rfl,rfl⟩
  obtain ⟨k,hk⟩ := hm.1
  have he : |(p.site (pre u) : ℝ) - i| ≤ (q.word.length : ℝ) := by
    exact_mod_cast (Cell.cell_size hk).1
  have hz : |(i:ℝ) - i| ≤ 400 * R := by rw [sub_self,abs_zero]; positivity
  refine he.trans ((H.2 u s₀ hlow hut ht).2 _ _ k _ (.inr hz) hk |>.trans ?_)
  have hg : (s₀:ℝ) ≤ u + R := by exact_mod_cast ht.trans (tsub_le_iff_right.mp hlow)
  linarith only [hg,hR,NNReal.coe_nonneg R]

lemma old (H : RegularWindow n s R i (400*R) h)
    (hh : 296 ≤ h) (hR : h ≤ (R:ℝ))
    (hlo : s-R ≤ s₀) (ht : s₀ ≤ s) (he : (s:ℝ) - s₀ ≤ h) :
    continuation n s i ≤ continuation n s₀ i + 300*h ∧
    continuation n s (i+1) ≤ continuation n s₀ i + 300*h := by
  have hi : |(i:ℝ) - i| ≤ 400 * R := by rw [sub_self,abs_zero]; positivity
  have hk : |((i+1:ℤ):ℝ) - i| = 1 := by push_cast; rw [add_sub_cancel_left,abs_one]
  have hj : |((i+1:ℤ):ℝ) - i| ≤ 400 * R := by rw [hk]; linarith only [hh,hR]
  have hd := ((H.2 s₀ s hlo ht le_rfl).1 i hi).2
  have hs := (abs_le.mp (H.1 s (hlo.trans ht) le_rfl (i+1) i hj hi)).2
  rw [hk] at hs
  constructor <;> linarith only [hd,hs,he,hh]

lemma nearby (he : |(e:ℝ) - i| ≤ 300 * R) {z : ℤ} (hz : |(z:ℝ) - e| ≤ (R:ℝ)) :
    |(z:ℝ) - i| ≤ 400 * R := by
  exact (abs_sub_le (z:ℝ) e i).trans (by linarith only [he,hz,NNReal.coe_nonneg R])

lemma band_space (H : RegularWindow n s R i (400*R) h) (hR : h ≤ (R:ℝ))
    (hlow : s-R ≤ u) (ht : u+ℓ ≤ s) (hw : w+1 ≤ h) (he : |(e:ℝ) - i| ≤ 300 * R) :
    ∀ y ∈ Ioc u (u+ℓ), ∀ j ∈ band e (w+1), ∀ k ∈ band e (w+1),
      |continuation n y j - continuation n y k| ≤ |(j : ℝ) - k| + h := by
  intro y hy j hj k hk
  have dist : ∀ z ∈ band e (w+1), |(z:ℝ) - i| ≤ 400 * R :=
    fun z hz => nearby he ((show |(z:ℝ) - e| ≤ w+1 from hz).trans (hw.trans hR))
  exact H.1 y (hlow.trans hy.1.le) (hy.2.trans ht) j k (dist j hj) (dist k hk)

lemma local_space (H : RegularWindow n s R i (400*R) h) (hlow : s-R ≤ u) (ht : u ≤ s)
    (hℓ : ℓ ≤ R) (hb : b ≤ 1/2) (he : |(e:ℝ) - i| ≤ 300 * R) :
    ∀ j : ℤ, |(j : ℝ) - e| ≤ b / 10^5 * ℓ →
      continuation n u j ≤ continuation n u e + (|(j : ℝ) - e| + h) := by
  intro j hj
  have hℓ' : (ℓ:ℝ) ≤ R := by exact_mod_cast hℓ
  have hd : |(j:ℝ) - e| ≤ R := hj.trans
    ((mul_le_of_le_one_left (NNReal.coe_nonneg ℓ) (by linarith only [hb])).trans hℓ')
  exact sub_le_iff_le_add'.mp (abs_le.mp (H.1 u hlow ht j e (nearby he hd)
    (by linarith only [he,NNReal.coe_nonneg R]))).2

lemma waiting (H : RegularWindow n s R i (400*R) h) (hR : h ≤ (R:ℝ))
    (hlow : s-R ≤ u) (ht : u+ℓ ≤ s) (hw : w+1 ≤ h) (he : |(e:ℝ) - i| ≤ 300 * R) :
    ∀ y : Time, u ≤ y → y ≤ u+ℓ → ∀ z ∈ band e w,
      continuation n y z ≤ continuation n u z + 147 * ((ℓ : ℝ) + h) := by
  intro y hy hy' z hz
  have hd : |(z:ℝ) - e| ≤ R := (show |(z:ℝ) - e| ≤ w from hz).trans
    (by linarith only [hw,hR])
  have hr := ((H.2 u y hlow hy (hy'.trans ht)).1 z (nearby he hd)).2
  have hy'' : (y:ℝ) ≤ u + ℓ := by exact_mod_cast hy'
  linarith only [hr,hy'']

end RegularWindow

end TetrominoDeposition.Sh.Upright.IntegerContacts

end
