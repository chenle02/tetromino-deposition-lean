/-
Le Chen. General-mark (e : Bool) insertion avoidance on windows avoiding u, for
passage, pval, open-window passage pO and hMaxB, and insertAt of fieldOf for e.
-/

module
public import TetrominoDeposition.Exchange.PriceIdentity.PassBefore
public import TetrominoDeposition.Exchange.PriceTable.InsertRouteEq

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology Classical

namespace TetrominoDeposition.Exchange.PriceIdentity

open Graphical Cell PriceTable
open PriceTable.InsertRouteEq (route_transfer_dir ring_add_of_ne)
open Ages.Insert

lemma mark_add_of_ne_gen {n : Counts} {b : Bits} {e : Bool} (hn : regular n)
    (z : ℤ) (u : Time) {a : ℤ} {v : Time} (hr : ring n a v) (hvu : v ≠ u) :
    addBit z (n z u) e b (a, leftLim (addRing z u n a) v) =
      b (a, leftLim (n a) v) := by
  have hleft := left_add (z := z) (u := u) (i := a) hn hr.1
  by_cases haz : a = z
  · subst a
    by_cases huv : u < v
    · have hm_le : n z u ≤ leftLim (n z) v := (hn z).2.1.le_leftLim huv
      have hidx : leftLim (addRing z u n z) v = leftLim (n z) v + 1 := by
        simpa [huv] using hleft
      rw [hidx]
      have h1 : ¬ (leftLim (n z) v + 1 < n z u) := by omega
      have h2 : leftLim (n z) v + 1 ≠ n z u := by omega
      simp [addBit, h1, h2]
    · have hvu_lt : v < u := lt_of_le_of_ne (le_of_not_gt huv) hvu
      have hm_lt : leftLim (n z) v < n z u := by
        have h1 : leftLim (n z) v < n z v := hr.2
        have h2 : n z v ≤ n z u := (hn z).2.1 (le_of_lt hvu_lt)
        omega
      have hidx : leftLim (addRing z u n z) v = leftLim (n z) v := by
        simpa [huv] using hleft
      rw [hidx]
      simp [addBit, hm_lt]
  · have hl : leftLim (addRing z u n a) v = leftLim (n a) v := by simpa [haz] using hleft
    rw [hl]
    simp [addBit, haz]

lemma fires_add_of_ne_gen {n : Counts} {b : Bits} {e : Bool} (hn : regular n)
    (z : ℤ) (u : Time) {a : ℤ} {v : Time} (hv0 : 0 < v) (hvu : v ≠ u) (g : Mark) :
    fires (addRing z u n) (marks (addBit z (n z u) e b)) a v g ↔
      fires n (marks b) a v g := by
  have hringiff := ring_add_of_ne hn z u hv0 hvu (a := a)
  constructor
  · rintro ⟨hrn', hb'⟩
    have hr : ring n a v := hringiff.mp hrn'
    refine ⟨hr, ?_⟩
    have hm := mark_add_of_ne_gen (b := b) (e := e) hn z u hr hvu
    have hbit : addBit z (n z u) e b (a, leftLim (addRing z u n a) v) =
        b (a, leftLim (n a) v) := hm
    have := congrArg cell hbit
    exact this.symm.trans hb'
  · rintro ⟨hr, hb⟩
    have hrn' : ring (addRing z u n) a v := hringiff.mpr hr
    refine ⟨hrn', ?_⟩
    have hm := mark_add_of_ne_gen (b := b) (e := e) hn z u hr hvu
    exact (congrArg cell hm).trans hb

lemma cover_add_of_ne_gen {n : Counts} {b : Bits} {e : Bool} (hn : regular n)
    (z : ℤ) (u : Time) {x : ℤ} {v : Time} (hv0 : 0 < v) (hvu : v ≠ u) :
    cover (addRing z u n) (marks (addBit z (n z u) e b)) x v ↔
      cover n (marks b) x v := by
  unfold cover
  apply exists_congr
  intro a0
  apply exists_congr
  intro g0
  exact and_congr (fires_add_of_ne_gen hn z u hv0 hvu g0) Iff.rfl

lemma route_transfer_iff_gen {n : Counts} {b : Bits} {e : Bool} {z : ℤ} {u : Time}
    (hn : regular n) (D : Set Time) (s : Time) {x : ℤ} {w : Set Time}
    {cs : List ℤ} {y q : ℤ}
    (hD : ∀ v ∈ D, 0 < v ∧ v ≠ u) (hwD : ∀ v ∈ w, v ∈ D)
    (hsub : ∀ v ∈ w, Ioo s v ⊆ w) :
    Route (addRing z u n) (marks (addBit z (n z u) e b)) s x w cs y q ↔
      Route n (marks b) s x w cs y q := by
  have hF1 : ∀ a v g, v ∈ D →
      (fires (addRing z u n) (marks (addBit z (n z u) e b)) a v g ↔ fires n (marks b) a v g) :=
    fun a v g hv => fires_add_of_ne_gen hn z u (hD v hv).1 (hD v hv).2 g
  have hC1 : ∀ x0 v, v ∈ D →
      (cover (addRing z u n) (marks (addBit z (n z u) e b)) x0 v ↔ cover n (marks b) x0 v) :=
    fun x0 v hv => cover_add_of_ne_gen hn z u (hD v hv).1 (hD v hv).2
  have hF2 : ∀ a v g, v ∈ D →
      (fires n (marks b) a v g ↔ fires (addRing z u n) (marks (addBit z (n z u) e b)) a v g) :=
    fun a v g hv => (hF1 a v g hv).symm
  have hC2 : ∀ x0 v, v ∈ D →
      (cover n (marks b) x0 v ↔ cover (addRing z u n) (marks (addBit z (n z u) e b)) x0 v) :=
    fun x0 v hv => (hC1 x0 v hv).symm
  constructor
  · intro h
    exact route_transfer_dir hF1 hC1 s h hwD hsub
  · intro h
    exact route_transfer_dir hF2 hC2 s h hwD hsub

lemma passage_eq_of_avoid_gen {n : Counts} {b : Bits} {e : Bool} {z : ℤ} {u : Time}
    (hn : regular n) {s t : Time} (x y : ℤ)
    (hwin : ∀ v ∈ Ioc s t, 0 < v ∧ v ≠ u)
    (hsub : ∀ v ∈ Ioc s t, Ioo s v ⊆ Ioc s t) :
    passage (addRing z u n) (marks (addBit z (n z u) e b)) s t x y =
      passage n (marks b) s t x y := by
  have hw : weightsAt (addRing z u n) (marks (addBit z (n z u) e b)) s t x y =
      weightsAt n (marks b) s t x y := by
    ext q
    apply exists_congr
    intro cs
    exact route_transfer_iff_gen hn {v | 0 < v ∧ v ≠ u} s (fun v hv => hv) hwin hsub
  unfold passage
  rw [hw]

lemma pval_eq_of_avoid_gen {n : Counts} {b : Bits} {e : Bool} {z : ℤ} {u : Time}
    (hn : regular n) {s t : Time} (x y : ℤ)
    (hwin : ∀ v ∈ Ioc s t, 0 < v ∧ v ≠ u)
    (hsub : ∀ v ∈ Ioc s t, Ioo s v ⊆ Ioc s t) :
    PriceSample.pval (addRing z u n) (addBit z (n z u) e b) s t x y =
      PriceSample.pval n b s t x y := by
  rw [WbMeas.pval_eq_wbmap, WbMeas.pval_eq_wbmap,
    passage_eq_of_avoid_gen hn x y hwin hsub]

lemma pval_rightWindow_eq_avoid_gen {n : Counts} {b : Bits} {e : Bool} {z : ℤ} {u : Time}
    (hn : regular n) {t hor : Time} (ht0 : u ≤ t) (x y : ℤ) :
    PriceSample.pval (addRing z u n) (addBit z (n z u) e b) t hor x y =
      PriceSample.pval n b t hor x y := by
  apply pval_eq_of_avoid_gen hn x y
  · intro v hv
    have hu_lt : u < v := lt_of_le_of_lt ht0 hv.1
    exact ⟨lt_of_le_of_lt (le_trans bot_le ht0) hv.1, Ne.symm (ne_of_lt hu_lt)⟩
  · intro v hv w hw
    exact ⟨hw.1, le_trans (le_of_lt hw.2) hv.2⟩

lemma dA_eq_avoid_gen {n : Counts} {b : Bits} {e : Bool} {z : ℤ} {u hor : Time}
    (hn : regular n) (l : Ordered.Offers) (y : ℤ) :
    PriceSample.dA (addRing z u n) (addBit z (n z u) e b) u hor l y =
      PriceSample.dA n b u hor l y := by
  unfold PriceSample.dA
  apply Finset.sup_congr rfl
  intro k _
  rw [pval_rightWindow_eq_avoid_gen hn (le_refl u)]

lemma dJ_eq_avoid_gen {n : Counts} {b : Bits} {e : Bool} {z : ℤ} {u hor : Time}
    (hn : regular n) (l : Ordered.Offers) (y : ℤ) :
    PriceSample.dJ (addRing z u n) (addBit z (n z u) e b) u hor l y =
      PriceSample.dJ n b u hor l y :=
  pval_rightWindow_eq_avoid_gen hn (le_refl u) y l.j

lemma pO_eq_of_avoid_gen {n : Counts} {b : Bits} {e : Bool} {z : ℤ} {u s : Time}
    (hn : regular n) (hs0 : 0 ≤ s) (x y : ℤ) :
    PassBefore.pO (addRing z u n) (addBit z (n z u) e b) s u x y =
      PassBefore.pO n b s u x y := by
  unfold PassBefore.pO
  apply congrArg DoubleRing.top
  ext q
  apply exists_congr
  intro cs
  apply route_transfer_iff_gen hn {v : Time | 0 < v ∧ v ≠ u} s (fun v hv => hv) _ _
  · intro v hv
    exact ⟨lt_of_le_of_lt hs0 hv.1, ne_of_lt hv.2⟩
  · intro v hv w hw
    exact ⟨hw.1, lt_trans hw.2 hv.2⟩

lemma hMaxB_eq_of_avoid_gen {n : Counts} {b : Bits} {e : Bool} {z : ℤ} {u : Time}
    (hn : regular n) (y : ℤ) :
    PassBefore.hMaxB (addRing z u n) (addBit z (n z u) e b) u y =
      PassBefore.hMaxB n b u y := by
  unfold PassBefore.hMaxB
  apply congrArg sSup
  apply congrArg Set.range
  funext x
  exact congrArg DoubleRing.real (pO_eq_of_avoid_gen (s := (0 : Time)) hn le_rfl x y)

lemma insertAt_eq_fieldOf_gen {n : Counts} (hn : regular n) (b : Bits) (z : ℤ)
    (u : Time) (e : Bool) :
    insertAt (z, e) u (fieldOf n b) =
      fieldOf (addRing z u n) (addBit z (n z u) e b) := by
  funext q v
  obtain ⟨y, e'⟩ := q
  exact (Ages.Insert.stream_add hn e e' b y v).symm

end TetrominoDeposition.Exchange.PriceIdentity
