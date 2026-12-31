/-
Le Chen. Equality of posA and posJ for bits that agree below the horizon,
and for bitsOf hor applied to a decoded regular field.
-/

module
public import TetrominoDeposition.Exchange.PriceIdentity.FieldDecode
public import TetrominoDeposition.Exchange.PriceSampleDefs

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology Classical

namespace TetrominoDeposition.Exchange.PriceIdentity

open Graphical Cell

lemma pval_below_of_bits {n : Counts} (hn : regular n) {b₁ b₂ : Bits} {hor : Time}
    (hbits : ∀ a k, k < n a hor → b₁ (a, k) = b₂ (a, k)) {s t : Time} (ht : t ≤ hor)
    (x y : ℤ) : PriceSample.pval n b₁ s t x y = PriceSample.pval n b₂ s t x y := by
  unfold PriceSample.pval
  rw [passage_eq_of_bits hn hbits ht x y]

lemma sMax_below_of_bits {n : Counts} (hn : regular n) {b₁ b₂ : Bits} {hor : Time}
    (hbits : ∀ a k, k < n a hor → b₁ (a, k) = b₂ (a, k)) (i : ℤ) :
    PriceSample.sMax n b₁ hor i = PriceSample.sMax n b₂ hor i := by
  unfold PriceSample.sMax
  have hfun : (fun x => PriceSample.pval n b₁ 0 hor x i) =
      (fun x => PriceSample.pval n b₂ 0 hor x i) :=
    funext (fun x => pval_below_of_bits hn hbits le_rfl x i)
  rw [hfun]

lemma mABot_below_of_bits {n : Counts} (hn : regular n) {b₁ b₂ : Bits} {hor : Time}
    (hbits : ∀ a k, k < n a hor → b₁ (a, k) = b₂ (a, k)) (l : Ordered.Offers) :
    PriceSample.mABot n b₁ hor l = PriceSample.mABot n b₂ hor l := by
  unfold PriceSample.mABot
  have hfun : (fun k : Fin l.size =>
      ((l.offer k : ℝ) : WithBot ℝ) + PriceSample.sMax n b₁ hor (l.site k)) =
      (fun k : Fin l.size =>
        ((l.offer k : ℝ) : WithBot ℝ) + PriceSample.sMax n b₂ hor (l.site k)) :=
    funext (fun k => by rw [sMax_below_of_bits hn hbits (l.site k)])
  rw [hfun]

lemma mJBot_below_of_bits {n : Counts} (hn : regular n) {b₁ b₂ : Bits} {hor : Time}
    (hbits : ∀ a k, k < n a hor → b₁ (a, k) = b₂ (a, k)) (l : Ordered.Offers) :
    PriceSample.mJBot n b₁ hor l = PriceSample.mJBot n b₂ hor l :=
  sMax_below_of_bits hn hbits l.j

lemma posA_below_of_bits {n : Counts} (hn : regular n) {b₁ b₂ : Bits} {hor s : Time}
    (hs : s ≤ hor) (hbits : ∀ a k, k < n a hor → b₁ (a, k) = b₂ (a, k)) (l : Ordered.Offers) :
    PriceSample.posA n b₁ hor l s = PriceSample.posA n b₂ hor l s := by
  have hws : PriceSample.winSitesA n b₁ hor l s = PriceSample.winSitesA n b₂ hor l s := by
    apply Set.ext
    intro w
    constructor
    · rintro ⟨k, x, hx⟩
      refine ⟨k, x, ?_⟩
      rw [pval_below_of_bits hn hbits hs x w,
        pval_below_of_bits hn hbits le_rfl w (l.site k),
        mABot_below_of_bits hn hbits l] at hx
      exact hx
    · rintro ⟨k, x, hx⟩
      refine ⟨k, x, ?_⟩
      rw [pval_below_of_bits hn hbits hs x w,
        pval_below_of_bits hn hbits le_rfl w (l.site k),
        mABot_below_of_bits hn hbits l]
      exact hx
  unfold PriceSample.posA
  rw [hws]

lemma posJ_below_of_bits {n : Counts} (hn : regular n) {b₁ b₂ : Bits} {hor s : Time}
    (hs : s ≤ hor) (hbits : ∀ a k, k < n a hor → b₁ (a, k) = b₂ (a, k)) (l : Ordered.Offers) :
    PriceSample.posJ n b₁ hor l s = PriceSample.posJ n b₂ hor l s := by
  have hws : PriceSample.winSitesJ n b₁ hor l s = PriceSample.winSitesJ n b₂ hor l s := by
    apply Set.ext
    intro w
    constructor
    · rintro ⟨x, hx⟩
      refine ⟨x, ?_⟩
      rw [pval_below_of_bits hn hbits hs x w,
        pval_below_of_bits hn hbits le_rfl w l.j,
        mJBot_below_of_bits hn hbits l] at hx
      exact hx
    · rintro ⟨x, hx⟩
      refine ⟨x, ?_⟩
      rw [pval_below_of_bits hn hbits hs x w,
        pval_below_of_bits hn hbits le_rfl w l.j,
        mJBot_below_of_bits hn hbits l]
      exact hx
  unfold PriceSample.posJ
  rw [hws]

lemma posA_field_decode {n : Counts} (hn : regular n) (b : Bits) (hor s : Time)
    (hs : s ≤ hor) (l : Ordered.Offers) :
    PriceSample.posA (countsOf (fieldOf n b)) (bitsOf hor (fieldOf n b)) hor l s =
      PriceSample.posA n b hor l s := by
  rw [countsOf_fieldOf hn b]
  apply posA_below_of_bits hn hs
  intro a k hk
  exact bitsOf_spec hn b hk

lemma posJ_field_decode {n : Counts} (hn : regular n) (b : Bits) (hor s : Time)
    (hs : s ≤ hor) (l : Ordered.Offers) :
    PriceSample.posJ (countsOf (fieldOf n b)) (bitsOf hor (fieldOf n b)) hor l s =
      PriceSample.posJ n b hor l s := by
  rw [countsOf_fieldOf hn b]
  apply posJ_below_of_bits hn hs
  intro a k hk
  exact bitsOf_spec hn b hk

end TetrominoDeposition.Exchange.PriceIdentity
