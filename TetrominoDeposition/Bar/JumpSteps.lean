/-
Le Chen. The jumps of the base total of the upright bar: their finite sum over the horizon,
and the jump at an added ring. Edge-first contact, as in T:sh-order. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Bar.JumpTarget
public import TetrominoDeposition.Bar.Transpose
public import TetrominoDeposition.Exchange.PriceIdentity.Telescope

@[expose] public section
noncomputable section

open Set
open scoped NNReal Classical

namespace TetrominoDeposition.Bar

open Graphical Cell
open Ages.Insert (addRing)
open Exchange.PriceIdentity (tiePrices)

variable {n : Counts} {u hor : Time} {a x y : ℤ} {l : Ordered.Offers} {bp : ℝ}

lemma rings_finite (hn : good n) (hor : Time) (J : Finset ℤ) :
    {v : Time | v ≤ hor ∧ ∃ a ∈ J, ring n a v}.Finite := by
  have hU : (⋃ a ∈ (J : Set ℤ), {t : Time | t ≤ hor ∧ ring n a t}).Finite :=
    J.finite_toSet.biUnion fun a _ => (hn.1 a).2.2.2.1 hor
  exact hU.subset fun v ⟨h1, a, ha, h2⟩ => mem_biUnion ha ⟨h1, h2⟩

/-- The value just before a ring, whatever its site is. -/
def leftValue (n : Counts) (hor : Time) (l : Ordered.Offers) (bp u : ℝ) : ℝ :=
  if h : ∃ a, ring n a u.toNNReal then
    WithBot.unbotD 0 (firstBot h.choose (fArr n edgeMarks u.toNNReal hor l bp)
      (hOpen n u.toNNReal) (labAt n edgeMarks u.toNNReal hor l bp)) else 0

lemma leftValue_ring (hn : good n) (hr : ring n a u) : leftValue n hor l bp (u : ℝ) =
    WithBot.unbotD 0 (firstBot a (fArr n edgeMarks u hor l bp) (hOpen n u)
      (labAt n edgeMarks u hor l bp)) := by
  have h : ∃ a, ring n a (u : ℝ).toNNReal := ⟨a, by rwa [Real.toNNReal_coe]⟩
  have hc : h.choose = a := Exchange.PriceIdentity.ring_unique_site hn.1 (u := u)
    (by simpa only [Real.toNNReal_coe] using h.choose_spec) hr
  unfold leftValue
  rw [dite_eq_left h, hc, Real.toNNReal_coe]

/-- The change of the base total is the finite sum of its jumps. -/
theorem jumpTelescope_of (hB : BaseSteady) : JumpTelescope := by
  intro n hn hor l bp hbp
  obtain ⟨J, hJ⟩ := hB n edgeMarks hn hor l
  have hfin := rings_finite hn hor J
  set R : Finset (ℤ × Time) := (J ×ˢ hfin.toFinset).filter fun p => ring n p.1 p.2 with hR
  have mem {p : ℤ × Time} : p ∈ R ↔ p.1 ∈ J ∧ p.2 ≤ hor ∧ ring n p.1 p.2 := by
    rw [hR, Finset.mem_filter, Finset.mem_product, hfin.mem_toFinset]
    exact ⟨fun h => ⟨h.1.1, h.1.2.1, h.2⟩, fun h => ⟨⟨h.1, h.2.1, p.1, h.1, h.2.2⟩, h.2.2⟩⟩
  refine ⟨R, fun p hp => (mem.1 hp).2, fun a v hv hr ha => ?_, ?_⟩
  · have haJ : a ∉ J := fun h => ha (mem.2 ⟨h, hv, hr⟩)
    obtain ⟨s₀, h0, hs⟩ := baseBelow n hn v hor a hv hr l bp hbp
    obtain ⟨s₁, h1, hq⟩ := Exchange.PriceIdentity.exists_low_avoiding_finset hn.1 hr.1 J
    obtain ⟨s, h2, h3⟩ := exists_between (max_lt h0 h1)
    have e1 := hs s ((le_max_left _ _).trans_lt h2) h3
    have e2 := hJ s v h3.le hv (fun c hc w hw1 hw2 hw => by
      rcases hw2.lt_or_eq with h | rfl
      · exact hq w (((le_max_right _ _).trans_lt h2).trans hw1) h c hc hw
      · exact haJ (Exchange.PriceIdentity.ring_unique_site hn.1 hw hr ▸ hc)) bp
    unfold ringJump baseVal
    rw [← e2, e1, sub_self]
  · set T : Finset ℝ := hfin.toFinset.image fun v : Time => (v : ℝ) with hT
    have hmem : ∀ w ∈ T, ∃ (a : ℤ) (v : Time), w = v ∧ a ∈ J ∧ ring n a v ∧ v ≤ hor := by
      intro w hw
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hw
      obtain ⟨h1, a, ha, h2⟩ := hfin.mem_toFinset.1 hv
      exact ⟨a, v, rfl, ha, h2, h1⟩
    have key := Exchange.PriceIdentity.Telescope.step_sum
      (f := fun s => baseVal n edgeMarks s.toNNReal hor l bp)
      (L := leftValue n hor l bp) (H := hor) T
      (fun w hw => by
        obtain ⟨a, v, rfl, -, hr, -⟩ := hmem w hw
        exact_mod_cast hr.1)
      (fun s t h0 hst ht hno => by
        have h2 : t.toNNReal ≤ hor := Real.toNNReal_le_iff_le_coe.2 ht
        unfold baseVal
        rw [hJ s.toNNReal t.toNNReal (Real.toNNReal_le_toNNReal hst) h2 (fun c hc v h3 h4 h5 =>
          hno v (Finset.mem_image.2 ⟨v, hfin.mem_toFinset.2 ⟨h4.trans h2, c, hc, h5⟩, rfl⟩)
            ⟨by rw [← Real.coe_toNNReal s h0]; exact h3,
              by rw [← Real.coe_toNNReal t (h0.trans hst)]; exact h4⟩) bp])
      (fun w hw _ => by
        obtain ⟨a, v, rfl, -, hr, hv⟩ := hmem w hw
        obtain ⟨s₀, h0, hs⟩ := baseBelow n hn v hor a hv hr l bp hbp
        refine ⟨s₀, by exact_mod_cast h0, fun s h1 h2 h3 => ?_⟩
        have hs' := Real.coe_toNNReal s h1
        unfold baseVal
        rw [leftValue_ring hn hr, hs s.toNNReal (by rw [← NNReal.coe_lt_coe, hs']; exact h2)
          (by rw [← NNReal.coe_lt_coe, hs']; exact h3)])
      _ hor rfl hor.coe_nonneg le_rfl
    have hfil : T.filter (· ≤ (hor : ℝ)) = T := Finset.filter_true_of_mem fun w hw => by
      obtain ⟨a, v, rfl, -, -, hv⟩ := hmem w hw
      exact_mod_cast hv
    rw [hfil] at key
    simp only [Real.toNNReal_coe, Real.toNNReal_zero] at key
    unfold baseChange
    rw [key]
    symm
    refine Finset.sum_nbij (fun p => (p.2 : ℝ)) (fun p hp => ?_) (fun p hp q hq h => ?_)
      (fun w hw => ?_) fun p hp => ?_
    · obtain ⟨h1, h2, h3⟩ := mem.1 hp
      exact Finset.mem_image.2 ⟨p.2, hfin.mem_toFinset.2 ⟨h2, p.1, h1, h3⟩, rfl⟩
    · have h1 := (mem.1 (Finset.mem_coe.1 hp)).2.2
      have h2 := (mem.1 (Finset.mem_coe.1 hq)).2.2
      have h3 : p.2 = q.2 := NNReal.coe_injective h
      rw [← h3] at h2
      exact Prod.ext (Exchange.PriceIdentity.ring_unique_site hn.1 h1 h2) h3
    · obtain ⟨a, v, rfl, ha, hr, hv⟩ := hmem w (Finset.mem_coe.1 hw)
      exact ⟨(a, v), Finset.mem_coe.2 (mem.2 ⟨ha, hv, hr⟩), rfl⟩
    · rw [leftValue_ring hn (mem.1 hp).2.2, Real.toNNReal_coe]
      rfl

/-! ### The jump at an added ring -/

/-- Where the site does not ring at `u`, the continuation just before `u` is the one at `u`. -/
lemma hOpen_quiet (h : ¬ ring n y u) : hOpen n u y = hMax n edgeMarks u y := by
  have hw (x : ℤ) : {q | ∃ cs, Route n edgeMarks 0 y (Ioo 0 u) cs x q} =
      weightsAt n edgeMarks 0 u x y :=
    Set.ext fun q => exists_congr fun cs => edge_window fun v hv =>
      ⟨fun h' => ⟨h'.1, h'.2.le⟩, fun h' => ⟨h'.1, lt_of_le_of_ne h'.2 fun e => h (e ▸ hv)⟩⟩
  unfold Bar.hOpen hMax
  refine congrArg sSup (congrArg range (funext fun x => ?_))
  unfold passOpen pval passage
  rw [hw]
  rfl

theorem jumpInsert_of (hI : InsertAvoid) : JumpInsert := by
  intro n hn r hor hr0 hr hq l bp a
  have hn' : good (addRing a r n) := Exchange.PriceTable.InsertChain.good_addRing hn hr0 hq
  have hra : ring (addRing a r n) a r :=
    Exchange.PriceIdentity.ring_addRing_self (z := a) hn.1 hr0
  have hp (x y : ℤ) : pval (addRing a r n) edgeMarks r hor x y = pval n edgeMarks r hor x y := by
    unfold pval
    rw [(hI n hn a r r hor x y).1 (.inl le_rfl)]
  have hA : dA (addRing a r n) edgeMarks r hor l = dA n edgeMarks r hor l :=
    funext fun y => Finset.sup_congr rfl fun k _ => by rw [hp]
  have hD : dJ (addRing a r n) edgeMarks r hor l = dJ n edgeMarks r hor l :=
    funext fun y => hp y l.j
  have hF : fArr (addRing a r n) edgeMarks r hor l bp = fArr n edgeMarks r hor l bp := by
    funext y; unfold fArr; rw [hA, hD]
  have hL : labAt (addRing a r n) edgeMarks r hor l bp = labAt n edgeMarks r hor l bp := by
    funext y; unfold labAt; rw [hF, hA, hD]
  have hH : hOpen (addRing a r n) r = hMax n edgeMarks r := by
    funext y
    rw [← hOpen_quiet (hq y)]
    unfold Bar.hOpen
    refine congrArg sSup (congrArg range (funext fun x => ?_))
    rw [(hI n hn a r 0 hor x y).2]
  unfold ringJump jumpAt baseVal
  rw [baseAtRing _ hn' r hor a hra l bp, hF, hL, hH]

end TetrominoDeposition.Bar
