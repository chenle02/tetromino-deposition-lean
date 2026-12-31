/-
Le Chen. Agreement of passages, arrivals, labels, continuation maxima and shifted
maxima between (n, b) and (countsOf fieldOf n b, bitsOf hor (fieldOf n b)) at cuts <= hor.
-/

module
public import TetrominoDeposition.Exchange.PriceIdentity.LabelBridge
public import TetrominoDeposition.Exchange.PriceIdentity.FieldDecode
public import TetrominoDeposition.Exchange.PriceIdentity.GBase

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology Classical

namespace TetrominoDeposition.Exchange.PriceIdentity

open Graphical Cell PriceTable

section BitsCongr

variable {n : Counts} {b₁ b₂ : Bits} {hor : Time} (hn : regular n)
variable (hbits : ∀ a : ℤ, ∀ k : ℕ, k < n a hor → b₁ (a, k) = b₂ (a, k))

lemma pval_eq_of_bits_at (hn : regular n) (hbits : ∀ a : ℤ, ∀ k : ℕ, k < n a hor → b₁ (a, k) = b₂ (a, k)) {s t : Time} (ht : t ≤ hor) (x y : ℤ) :
    PriceSample.pval n b₁ s t x y = PriceSample.pval n b₂ s t x y := by
  rw [WbMeas.pval_eq_wbmap, WbMeas.pval_eq_wbmap,
    passage_eq_of_bits hn hbits ht x y]

lemma dA_eq_of_bits_at {r : Time} (hn : regular n) (hbits : ∀ a : ℤ, ∀ k : ℕ, k < n a hor → b₁ (a, k) = b₂ (a, k)) (l : Ordered.Offers) (y : ℤ) :
    PriceSample.dA n b₁ r hor l y = PriceSample.dA n b₂ r hor l y := by
  unfold PriceSample.dA
  apply Finset.sup_congr rfl
  intro k _
  rw [pval_eq_of_bits_at hn hbits (le_refl hor) y (l.site k)]

lemma dJ_eq_of_bits_at {r : Time} (hn : regular n) (hbits : ∀ a : ℤ, ∀ k : ℕ, k < n a hor → b₁ (a, k) = b₂ (a, k)) (l : Ordered.Offers) (y : ℤ) :
    PriceSample.dJ n b₁ r hor l y = PriceSample.dJ n b₂ r hor l y :=
  pval_eq_of_bits_at hn hbits (le_refl hor) y l.j

lemma fArr_eq_of_bits_at {r : Time} (hn : regular n) (hbits : ∀ a : ℤ, ∀ k : ℕ, k < n a hor → b₁ (a, k) = b₂ (a, k)) (bp : ℝ) (l : Ordered.Offers) (y : ℤ) :
    PriceSample.fArr n b₁ r hor l bp y = PriceSample.fArr n b₂ r hor l bp y := by
  unfold PriceSample.fArr
  rw [dA_eq_of_bits_at hn hbits l y, dJ_eq_of_bits_at hn hbits l y]

lemma labAt_eq_of_bits_at {r : Time} (hn : regular n) (hbits : ∀ a : ℤ, ∀ k : ℕ, k < n a hor → b₁ (a, k) = b₂ (a, k)) (bp : ℝ) (l : Ordered.Offers) (y : ℤ) :
    PriceSample.labAt n b₁ r hor l bp y = PriceSample.labAt n b₂ r hor l bp y := by
  unfold PriceSample.labAt
  rw [fArr_eq_of_bits_at hn hbits bp l y, dA_eq_of_bits_at hn hbits l y,
    dJ_eq_of_bits_at hn hbits l y]

lemma hMax_eq_of_bits_at (hn : regular n) (hbits : ∀ a : ℤ, ∀ k : ℕ, k < n a hor → b₁ (a, k) = b₂ (a, k)) {r : Time} (hr : r ≤ hor) (y : ℤ) :
    PriceSample.hMax n b₁ r y = PriceSample.hMax n b₂ r y := by
  unfold PriceSample.hMax
  apply congrArg sSup
  apply congrArg Set.range
  funext x
  exact pval_eq_of_bits_at hn hbits hr x y

lemma pO_eq_of_bits_at (hn : regular n) (hbits : ∀ a : ℤ, ∀ k : ℕ, k < n a hor → b₁ (a, k) = b₂ (a, k)) {u : Time} (hu : u ≤ hor) (x y : ℤ) :
    PassBefore.pO n b₁ 0 u x y = PassBefore.pO n b₂ 0 u x y := by
  unfold PassBefore.pO
  apply congrArg DoubleRing.top
  apply Set.ext
  intro q
  constructor
  · rintro ⟨cs, hcs⟩
    refine ⟨cs, route_transfer hn hbits hcs ?_⟩
    intro v hv
    exact le_trans (le_of_lt hv.2) hu
  · rintro ⟨cs, hcs⟩
    refine ⟨cs, route_transfer (b₁ := b₂) (b₂ := b₁) hn
      (fun a k hk => (hbits a k hk).symm) hcs ?_⟩
    intro v hv
    exact le_trans (le_of_lt hv.2) hu

lemma hMaxB_eq_of_bits_at (hn : regular n) (hbits : ∀ a : ℤ, ∀ k : ℕ, k < n a hor → b₁ (a, k) = b₂ (a, k)) {u : Time} (hu : u ≤ hor) (y : ℤ) :
    PassBefore.hMaxB n b₁ u y = PassBefore.hMaxB n b₂ u y := by
  unfold PassBefore.hMaxB
  apply congrArg sSup
  apply congrArg Set.range
  funext x
  rw [pO_eq_of_bits_at hn hbits hu x y]

lemma bridgeAt_eq_of_bits_at (hn : regular n) (hbits : ∀ a : ℤ, ∀ k : ℕ, k < n a hor → b₁ (a, k) = b₂ (a, k)) {u : Time} (hu : u ≤ hor) {a : ℤ}
    (hra : ring n a u) (w : ℤ) :
    bridgeAt n b₁ u a w = bridgeAt n b₂ u a w := by
  have hk : leftLim (n a) u < n a hor :=
    lt_of_lt_of_le hra.2 ((hn a).2.1 hu)
  have hb := hbits a (leftLim (n a) u) hk
  rw [BelowMeas.bridgeAt_by_bit, BelowMeas.bridgeAt_by_bit, hb]

lemma fAb_eq_of_bits_at (hn : regular n) (hbits : ∀ a : ℤ, ∀ k : ℕ, k < n a hor → b₁ (a, k) = b₂ (a, k)) {u : Time} (hu : u ≤ hor) {a : ℤ}
    (hra : ring n a u) (l : Ordered.Offers) (bp : ℝ) (y : ℤ) :
    fAb n b₁ u a hor l bp y = fAb n b₂ u a hor l bp y := by
  unfold fAb dAb dJb
  rw [dA_eq_of_bits_at hn hbits l y, dA_eq_of_bits_at hn hbits l a,
    dJ_eq_of_bits_at hn hbits l y, dJ_eq_of_bits_at hn hbits l a,
    bridgeAt_eq_of_bits_at hn hbits hu hra y]

lemma labAb_eq_of_bits_at (hn : regular n) (hbits : ∀ a : ℤ, ∀ k : ℕ, k < n a hor → b₁ (a, k) = b₂ (a, k)) {u : Time} (hu : u ≤ hor) {a : ℤ}
    (hra : ring n a u) (l : Ordered.Offers) (bp : ℝ) (y : ℤ) :
    labAb n b₁ u a hor l bp y = labAb n b₂ u a hor l bp y := by
  unfold labAb
  rw [show dAb n b₁ u a hor l y = dAb n b₂ u a hor l y from by
      unfold dAb
      rw [dA_eq_of_bits_at hn hbits l y, dA_eq_of_bits_at hn hbits l a,
        bridgeAt_eq_of_bits_at hn hbits hu hra y],
    show dJb n b₁ u a hor l y = dJb n b₂ u a hor l y from by
      unfold dJb
      rw [dJ_eq_of_bits_at hn hbits l y, dJ_eq_of_bits_at hn hbits l a,
        bridgeAt_eq_of_bits_at hn hbits hu hra y]]

lemma gBot_eq_of_bits_at (hn : regular n) (hbits : ∀ a : ℤ, ∀ k : ℕ, k < n a hor → b₁ (a, k) = b₂ (a, k)) {r : Time} (hr : r ≤ hor) (l : Ordered.Offers) (bp : ℝ) :
    gBot n b₁ r hor l bp = gBot n b₂ r hor l bp := by
  unfold gBot
  apply congrArg sSup
  apply congrArg Set.range
  funext y
  rw [hMax_eq_of_bits_at hn hbits hr y]
  congr 1
  exact shiftArr_congr_at (fArr_eq_of_bits_at hn hbits bp l y)
    (fArr_eq_of_bits_at hn hbits bp l (y + 1))
    (labAt_eq_of_bits_at hn hbits bp l y) (labAt_eq_of_bits_at hn hbits bp l (y + 1))

lemma gLeftBot_eq_of_bits_at (hn : regular n) (hbits : ∀ a : ℤ, ∀ k : ℕ, k < n a hor → b₁ (a, k) = b₂ (a, k)) {u : Time} (hu : u ≤ hor) (a : ℤ)
    (hra : ring n a u) (l : Ordered.Offers) (bp : ℝ) :
    BelowMeas.gLeftBot n b₁ u a hor l bp = BelowMeas.gLeftBot n b₂ u a hor l bp := by
  unfold BelowMeas.gLeftBot gSup
  apply congrArg sSup
  apply congrArg Set.range
  funext y
  rw [hMaxB_eq_of_bits_at hn hbits hu y]
  congr 1
  exact shiftArr_congr_at (fAb_eq_of_bits_at hn hbits hu hra l bp y)
      (fAb_eq_of_bits_at hn hbits hu hra l bp (y + 1))
      (labAb_eq_of_bits_at hn hbits hu hra l bp y)
      (labAb_eq_of_bits_at hn hbits hu hra l bp (y + 1))

end BitsCongr

lemma gBot_decode_fieldOf {n : Counts} {b : Bits} (hn : regular n)
    {r hor : Time} (hr : r ≤ hor) (l : Ordered.Offers) (bp : ℝ) :
    gBot (countsOf (fieldOf n b)) (bitsOf hor (fieldOf n b)) r hor l bp =
      gBot n b r hor l bp := by
  rw [countsOf_fieldOf hn b]
  exact gBot_eq_of_bits_at hn (fun a k hk => bitsOf_spec hn b hk) hr l bp

lemma gLeftBot_decode_fieldOf {n : Counts} {b : Bits} (hn : regular n)
    {u hor : Time} (hu : u ≤ hor) (a : ℤ) (hra : ring n a u) (l : Ordered.Offers) (bp : ℝ) :
    BelowMeas.gLeftBot (countsOf (fieldOf n b)) (bitsOf hor (fieldOf n b)) u a hor l bp =
      BelowMeas.gLeftBot n b u a hor l bp := by
  rw [countsOf_fieldOf hn b]
  exact gLeftBot_eq_of_bits_at hn (fun a k hk => bitsOf_spec hn b hk) hu a hra l bp

end TetrominoDeposition.Exchange.PriceIdentity
