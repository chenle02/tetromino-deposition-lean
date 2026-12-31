/-
Le Chen. On windows avoiding the insertion time u and 0, the inserted system
(addRing, addBit) has the same rings, firings, covers, routes, passage and pval as
the original regular system (no ring-freeness at u is needed).
-/
module

public import TetrominoDeposition.Exchange.PriceTable.WbMeas
public import TetrominoDeposition.Ages.InsertRing

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology Classical

namespace TetrominoDeposition.Exchange.PriceTable

open Graphical Cell

namespace InsertRouteEq

open Ages.Insert

lemma ring_add_of_ne {n : Counts} (hn : regular n) (z : ℤ) (u : Time) {a : ℤ} {v : Time}
    (hv0 : 0 < v) (hvu : v ≠ u) :
    ring (addRing z u n) a v ↔ ring n a v := by
  have hleft := left_add (z := z) (u := u) (i := a) hn hv0
  unfold ring
  rw [hleft]
  by_cases haz : a = z
  · subst a
    by_cases huv : u < v
    · have huvle : u ≤ v := le_of_lt huv
      simp [addRing, huv, huvle]
    · have hvule : ¬ u ≤ v := fun h => huv (lt_of_le_of_ne h (Ne.symm hvu))
      simp [addRing, huv, hvule]
  · simp [addRing, haz]

lemma mark_add_of_ne {n : Counts} {b : Bits} (hn : regular n) (z : ℤ) (u : Time)
    {a : ℤ} {v : Time} (hr : ring n a v) (hvu : v ≠ u) :
    addBit z (n z u) true b (a, leftLim (addRing z u n a) v) = b (a, leftLim (n a) v) := by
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

lemma fires_add_of_ne {n : Counts} {b : Bits} (hn : regular n) (z : ℤ) (u : Time)
    {a : ℤ} {v : Time} (hv0 : 0 < v) (hvu : v ≠ u) (g : Mark) :
    fires (addRing z u n) (marks (addBit z (n z u) true b)) a v g ↔
      fires n (marks b) a v g := by
  have hringiff := ring_add_of_ne hn z u hv0 hvu (a := a)
  constructor
  · rintro ⟨hrn', hb'⟩
    have hr : ring n a v := hringiff.mp hrn'
    refine ⟨hr, ?_⟩
    have hm := mark_add_of_ne (b := b) hn z u hr hvu
    have hbit : addBit z (n z u) true b (a, leftLim (addRing z u n a) v) = b (a, leftLim (n a) v) := hm
    have := congrArg cell hbit
    exact this.symm.trans hb'
  · rintro ⟨hr, hb⟩
    have hrn' : ring (addRing z u n) a v := hringiff.mpr hr
    refine ⟨hrn', ?_⟩
    have hm := mark_add_of_ne (b := b) hn z u hr hvu
    exact (congrArg cell hm).trans hb

lemma cover_add_of_ne {n : Counts} {b : Bits} (hn : regular n) (z : ℤ) (u : Time)
    {x : ℤ} {v : Time} (hv0 : 0 < v) (hvu : v ≠ u) :
    cover (addRing z u n) (marks (addBit z (n z u) true b)) x v ↔
      cover n (marks b) x v := by
  unfold cover
  apply exists_congr
  intro a0
  apply exists_congr
  intro g0
  exact and_congr (fires_add_of_ne hn z u hv0 hvu g0) Iff.rfl

lemma route_transfer_dir {n1 n2 : Counts} {b1 b2 : Marks} {D : Set Time}
    (hF : ∀ a v g, v ∈ D → (fires n1 b1 a v g ↔ fires n2 b2 a v g))
    (hC : ∀ x v, v ∈ D → (cover n1 b1 x v ↔ cover n2 b2 x v))
    (s : Time) {x : ℤ} {w : Set Time} {cs : List ℤ} {y q : ℤ}
    (h : Route n1 b1 s x w cs y q) :
    (∀ v ∈ w, v ∈ D) → (∀ v ∈ w, Ioo s v ⊆ w) → Route n2 b2 s x w cs y q := by
  induction h with
  | @stop x w hnone =>
      intro hwD hsub
      apply Route.stop
      intro v hv hcov
      exact hnone v hv ((hC x v (hwD v hv)).mpr hcov)
  | @step x w u a g c rest y z hu fire hit last read tail ih =>
      intro hwD hsub
      have hwD_tail : ∀ v ∈ Ioo s u, v ∈ D := fun v hv => hwD v (hsub u hu hv)
      have hsub_tail : ∀ v ∈ Ioo s u, Ioo s v ⊆ Ioo s u :=
        fun v hv => Ioo_subset_Ioo_right (le_of_lt hv.2)
      have fire2 : fires n2 b2 a u g := (hF a u g (hwD u hu)).mp fire
      have last2 : ∀ v ∈ w, cover n2 b2 x v → v ≤ u := by
        intro v hv hcov
        exact last v hv ((hC x v (hwD v hv)).mpr hcov)
      exact Route.step hu fire2 hit last2 read (ih hwD_tail hsub_tail)

lemma route_transfer_iff {n : Counts} {b : Bits} {z : ℤ} {u : Time} (hn : regular n)
    (D : Set Time) (s : Time) {x : ℤ} {w : Set Time} {cs : List ℤ} {y q : ℤ}
    (hD : ∀ v ∈ D, 0 < v ∧ v ≠ u) (hwD : ∀ v ∈ w, v ∈ D)
    (hsub : ∀ v ∈ w, Ioo s v ⊆ w) :
    Route (addRing z u n) (marks (addBit z (n z u) true b)) s x w cs y q ↔
      Route n (marks b) s x w cs y q := by
  have hF1 : ∀ a v g, v ∈ D →
      (fires (addRing z u n) (marks (addBit z (n z u) true b)) a v g ↔ fires n (marks b) a v g) :=
    fun a v g hv => fires_add_of_ne hn z u (hD v hv).1 (hD v hv).2 g
  have hC1 : ∀ x0 v, v ∈ D →
      (cover (addRing z u n) (marks (addBit z (n z u) true b)) x0 v ↔ cover n (marks b) x0 v) :=
    fun x0 v hv => cover_add_of_ne hn z u (hD v hv).1 (hD v hv).2
  have hF2 : ∀ a v g, v ∈ D →
      (fires n (marks b) a v g ↔ fires (addRing z u n) (marks (addBit z (n z u) true b)) a v g) :=
    fun a v g hv => (hF1 a v g hv).symm
  have hC2 : ∀ x0 v, v ∈ D →
      (cover n (marks b) x0 v ↔ cover (addRing z u n) (marks (addBit z (n z u) true b)) x0 v) :=
    fun x0 v hv => (hC1 x0 v hv).symm
  constructor
  · intro h
    exact route_transfer_dir hF1 hC1 s h hwD hsub
  · intro h
    exact route_transfer_dir hF2 hC2 s h hwD hsub

lemma passage_eq_of_avoid {n : Counts} {b : Bits} {z : ℤ} {u : Time} (hn : regular n)
    {s t : Time} (x y : ℤ)
    (hwin : ∀ v ∈ Ioc s t, 0 < v ∧ v ≠ u)
    (hsub : ∀ v ∈ Ioc s t, Ioo s v ⊆ Ioc s t) :
    passage (addRing z u n) (marks (addBit z (n z u) true b)) s t x y =
      passage n (marks b) s t x y := by
  have hw : weightsAt (addRing z u n) (marks (addBit z (n z u) true b)) s t x y =
      weightsAt n (marks b) s t x y := by
    ext q
    apply exists_congr
    intro cs
    exact route_transfer_iff hn {v | 0 < v ∧ v ≠ u} s (fun v hv => hv) hwin hsub
  unfold passage
  rw [hw]

lemma pval_eq_of_avoid {n : Counts} {b : Bits} {z : ℤ} {u : Time} (hn : regular n)
    {s t : Time} (x y : ℤ)
    (hwin : ∀ v ∈ Ioc s t, 0 < v ∧ v ≠ u)
    (hsub : ∀ v ∈ Ioc s t, Ioo s v ⊆ Ioc s t) :
    PriceSample.pval (addRing z u n) (addBit z (n z u) true b) s t x y =
      PriceSample.pval n b s t x y := by
  rw [WbMeas.pval_eq_wbmap, WbMeas.pval_eq_wbmap,
    passage_eq_of_avoid hn x y hwin hsub]

end InsertRouteEq

end TetrominoDeposition.Exchange.PriceTable
