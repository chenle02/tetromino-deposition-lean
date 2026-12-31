/-
Le Chen. Second statement. The exchanges and the fillings, and their clauses at every
point. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Exchange.OperationsViews

@[expose] public section
noncomputable section

open Function Set
open scoped Classical

namespace TetrominoDeposition.Exchange.Ops

open Shells
open Cell (AxisZ Copies Horizon exchangeAt fillAt)

/-- The clauses of `Shells.AxisShift` for one translation. -/
def Translates (C : ℝ → ℤ → AxisZ → AxisZ) : Prop :=
  ∀ a d X, RegularAxis X → RegularAxis (C a d X) ∧
    ∀ t i e, Launch (C a d X) t (i,e) ↔ t ≠ 0 ∧ Launch X (t+a) (i+d,e)

variable {C : ℝ → ℤ → AxisZ → AxisZ} (hC : Translates C) (A : ℝ)

/-- The good set. -/
def Good (C : ℝ → ℤ → AxisZ → AxisZ) (A : ℝ) : Set Pairs :=
  {z | (∀ k, ¬ Launch z.2.1 (z.1.1.1-A) k ∧ ¬ Launch z.2.2 (z.1.2.1-A) k) ∧
    Clean (z.1.1.1-A) (z.1.2.1-A) (view C A z)}

/-- The views of good points with cuts o. -/
abbrev At (A : ℝ) (o : Cut × Cut) : Set Copies := Views (o.1.1-A) (o.2.1-A)

/-- The point with cuts o and views W, or z if there is none. -/
def put (o : Cut × Cut) (W : Copies) (z : Pairs) : Pairs :=
  if h : W ∈ At A o then (o,⟨C (-(o.1.1-A)) (-o.1.2) W.1,(hC _ _ _ h.1.1).1⟩,
    ⟨C (-(o.2.1-A)) (-o.2.2) W.2,(hC _ _ _ h.1.2).1⟩) else z

/-- The filled views. A bad filling is replaced by the empty clocks. -/
def fillTo (o : Cut × Cut) (b : Horizon) (Z v : Copies) : Copies :=
  if fillAt b Z v ∈ At A o then fillAt b Z v else fillAt b Z 0

def swap (b : Horizon) (z : Pairs) : Pairs :=
  if z ∈ Good C A then put hC A z.1 (exchangeAt b (view C A z)) z else z

def fill (b : Horizon) (z : Pairs) (v : Clock × Clock) : Pairs :=
  if z ∈ Good C A then put hC A z.1 (fillTo A z.1 b (view C A z) (values v)) z else z

variable {A} {b c : Horizon} {z z' : Pairs} {o : Cut × Cut} {W Z v w : Copies}

include hC in
lemma good_view (hz : z ∈ Good C A) : view C A z ∈ At A z.1 :=
  ⟨⟨(hC _ _ _ z.2.1.2).1,(hC _ _ _ z.2.2.2).1⟩,hz.2⟩

lemma put_spec (hW : W ∈ At A o) : put hC A o W z ∈ Good C A ∧ (put hC A o W z).1 = o ∧
    view C A (put hC A o W z) = W := by
  have e : put hC A o W z = (o,⟨C (-(o.1.1-A)) (-o.1.2) W.1,(hC _ _ _ hW.1.1).1⟩,
    ⟨C (-(o.2.1-A)) (-o.2.2) W.2,(hC _ _ _ hW.1.2).1⟩) := dite_eq_left hW
  have hv : view C A (put hC A o W z) = W := by
    rw [e]
    exact Prod.ext (lift_view hC _ _ hW.1.1 fun k => (hW.2.1 k).1)
      (lift_view hC _ _ hW.1.2 fun k => (hW.2.1 k).2.2.2)
  have h1 : (put hC A o W z).1 = o := by rw [e]
  refine ⟨⟨fun k => ?_,?_⟩,h1,hv⟩
  · rw [e]
    exact ⟨lift_quiet hC _ _ hW.1.1 k,lift_quiet hC _ _ hW.1.2 k⟩
  · rw [hv,h1]
    exact hW.2

include hC in
lemma faithful (hz : z ∈ Good C A) (hz' : z' ∈ Good C A) (h : z.1 = z'.1)
    (hv : view C A z = view C A z') : z = z' := by
  obtain ⟨o,X,Y⟩ := z
  obtain ⟨o',X',Y'⟩ := z'
  obtain rfl : o = o' := h
  have h1 := congrArg (fun W : Copies => C (-(o.1.1-A)) (-o.1.2) W.1) hv
  have h2 := congrArg (fun W : Copies => C (-(o.2.1-A)) (-o.2.2) W.2) hv
  simp only [view] at h1 h2
  rw [view_lift hC _ _ X.2 fun k => (hz.1 k).1,view_lift hC _ _ X'.2 fun k => (hz'.1 k).1] at h1
  rw [view_lift hC _ _ Y.2 fun k => (hz.1 k).2,view_lift hC _ _ Y'.2 fun k => (hz'.1 k).2] at h2
  exact Prod.ext rfl (Prod.ext (Subtype.ext h1) (Subtype.ext h2))

/-- A good point is determined by its cuts and views. -/
lemma put_eq (hz : z ∈ Good C A) (hz' : view C A z = W) (ho : z.1 = o) {y : Pairs} :
    put hC A o W y = z := by
  subst hz' ho
  obtain ⟨h1,h2,h3⟩ := put_spec hC (z := y) (good_view hC hz)
  exact faithful hC h1 hz h2 h3

/-! ### Filled views -/

lemma fillTo_mem (hZ : Z ∈ At A o) : fillTo A o b Z v ∈ At A o := by
  unfold fillTo
  split_ifs with h
  · exact h
  · exact clear_views hZ

lemma fillTo_exact (h : fillAt b Z v ∈ At A o) : fillTo A o b Z v = fillAt b Z v := ite_eq_left h

lemma fillAt_fillTo : fillAt b (fillTo A o b Z v) w = fillAt b Z w := by
  unfold fillTo
  split_ifs <;> exact Cell.fill_twice b _ _ _

/-- A filling reads the views off the hole only. -/
lemma fillTo_congr {Z' : Copies} (h : ∀ w, fillAt b Z w = fillAt b Z' w) :
    fillTo A o b Z v = fillTo A o b Z' v := by unfold fillTo; rw [h,h]

lemma fillTo_swap (h : b ≤ c) :
    fillTo A o b (exchangeAt c Z) v.swap = exchangeAt c (fillTo A o b Z v) := by
  have h0 : fillAt b (exchangeAt c Z) 0 = exchangeAt c (fillAt b Z 0) := two_holes h Z 0
  unfold fillTo
  rw [two_holes h,h0]
  simp only [exchange_iff]
  split_ifs <;> rfl

lemma fillTo_zero (hZ : Z ∈ At A o) : fillTo A o b Z 0 = fillAt b Z 0 :=
  fillTo_exact (clear_views hZ)

/-! ### The maps -/

lemma swap_off (hz : z ∉ Good C A) : swap hC A b z = z := ite_eq_right hz
lemma fill_off (hz : z ∉ Good C A) (v : Clock × Clock) : fill hC A b z v = z := ite_eq_right hz

lemma swap_spec (hz : z ∈ Good C A) : swap hC A b z ∈ Good C A ∧ (swap hC A b z).1 = z.1 ∧
    view C A (swap hC A b z) = exchangeAt b (view C A z) := by
  rw [swap,ite_eq_left hz]
  exact put_spec hC (exchange_views (good_view hC hz))

lemma fill_spec (hz : z ∈ Good C A) (v : Clock × Clock) : fill hC A b z v ∈ Good C A ∧
    (fill hC A b z v).1 = z.1 ∧
      view C A (fill hC A b z v) = fillTo A z.1 b (view C A z) (values v) := by
  rw [fill,ite_eq_left hz]
  exact put_spec hC (fillTo_mem (good_view hC hz))

lemma swap_twice (b : Horizon) : Involutive (swap hC A b) := by
  intro z
  by_cases hz : z ∈ Good C A
  · obtain ⟨h1,h2,h3⟩ := swap_spec hC (b := b) hz
    obtain ⟨k1,k2,k3⟩ := swap_spec hC (b := b) h1
    exact faithful hC k1 hz (k2.trans h2) (by rw [k3,h3]; exact Cell.exchange_twice b _)
  · rw [swap_off hC hz,swap_off hC hz]

lemma swap_comm (b c : Horizon) : Function.Commute (swap hC A b) (swap hC A c) := by
  intro z
  by_cases hz : z ∈ Good C A
  · obtain ⟨h1,h2,h3⟩ := swap_spec hC (b := c) hz
    obtain ⟨k1,k2,k3⟩ := swap_spec hC (b := b) h1
    obtain ⟨h1',h2',h3'⟩ := swap_spec hC (b := b) hz
    obtain ⟨k1',k2',k3'⟩ := swap_spec hC (b := c) h1'
    refine faithful hC k1 k1' ((k2.trans h2).trans (k2'.trans h2').symm) ?_
    rw [k3,h3,k3',h3']
    exact Cell.exchange_commute b c _
  · rw [swap_off hC hz,swap_off hC hz,swap_off hC hz]

lemma fill_overwrite (b : Horizon) (z : Pairs) (v w : Clock × Clock) :
    fill hC A b (fill hC A b z v) w = fill hC A b z w := by
  by_cases hz : z ∈ Good C A
  · obtain ⟨h1,h2,h3⟩ := fill_spec hC (b := b) hz v
    obtain ⟨k1,k2,k3⟩ := fill_spec hC (b := b) h1 w
    obtain ⟨m1,m2,m3⟩ := fill_spec hC (b := b) hz w
    refine faithful hC k1 m1 ((k2.trans h2).trans m2.symm) ?_
    rw [k3,m3,h3,h2]
    exact fillTo_congr fun _ => fillAt_fillTo
  · rw [fill_off hC hz,fill_off hC hz]

lemma fill_swap (h : b ≤ c) (z : Pairs) (v : Clock × Clock) :
    fill hC A b (swap hC A c z) v.swap = swap hC A c (fill hC A b z v) := by
  by_cases hz : z ∈ Good C A
  · obtain ⟨h1,h2,h3⟩ := swap_spec hC (b := c) hz
    obtain ⟨k1,k2,k3⟩ := fill_spec hC (b := b) h1 v.swap
    obtain ⟨m1,m2,m3⟩ := fill_spec hC (b := b) hz v
    obtain ⟨n1,n2,n3⟩ := swap_spec hC (b := c) m1
    refine faithful hC k1 n1 ((k2.trans h2).trans (n2.trans m2).symm) ?_
    rw [k3,n3,m3,h3,h2]
    exact fillTo_swap (v := values v) h
  · rw [swap_off hC hz,fill_off hC hz,fill_off hC hz,swap_off hC hz]

lemma fill_inside (h : c ≤ b) (z : Pairs) (v : Clock × Clock) :
    fill hC A b (swap hC A c z) v = fill hC A b z v := by
  by_cases hz : z ∈ Good C A
  · obtain ⟨h1,h2,h3⟩ := swap_spec hC (b := c) hz
    obtain ⟨k1,k2,k3⟩ := fill_spec hC (b := b) h1 v
    obtain ⟨m1,m2,m3⟩ := fill_spec hC (b := b) hz v
    refine faithful hC k1 m1 ((k2.trans h2).trans m2.symm) ?_
    rw [k3,m3,h3,h2]
    exact fillTo_congr fun w => Cell.fill_nested b c h _ w
  · rw [swap_off hC hz]

lemma fill_exact (hz : z ∈ Good C A) (hz' : z' ∈ Good C A) (h : z.1 = z'.1) (v : Clock × Clock)
    (hv : view C A z' = fillAt b (view C A z) (values v)) : fill hC A b z v = z' := by
  obtain ⟨h1,h2,h3⟩ := fill_spec hC (b := b) hz v
  refine faithful hC h1 hz' (h2.trans h) (h3.trans ?_)
  rw [hv]
  exact fillTo_exact (hv ▸ h ▸ good_view hC hz')

/-- The filling always has views of the form asked for. -/
lemma fill_form (hz : z ∈ Good C A) (v : Clock × Clock) :
    ∃ v' : Clock × Clock, view C A (fill hC A b z v) = fillAt b (view C A z) (values v') := by
  rw [(fill_spec hC hz v).2.2]
  unfold fillTo
  split_ifs
  · exact ⟨v,rfl⟩
  · exact ⟨(⟨0,empty_axis⟩,⟨0,empty_axis⟩),rfl⟩

lemma fill_outside (b : Horizon) (z z' : Pairs) :
    (∀ v, fill hC A b z v = fill hC A b z' v) ↔ z = z' ∨ (z ∈ Good C A ∧ z' ∈ Good C A ∧
      z.1 = z'.1 ∧ SameOutside b (view C A z) (view C A z')) := by
  let u : Clock × Clock := (⟨0,empty_axis⟩,⟨0,empty_axis⟩)
  constructor
  · intro h
    have hu := h u
    by_cases hz : z ∈ Good C A
    · obtain ⟨h1,h2,h3⟩ := fill_spec hC (b := b) hz u
      have hz' : z' ∈ Good C A := by
        by_contra hn
        rw [fill_off hC hn u] at hu
        exact hn (hu ▸ h1)
      obtain ⟨k1,k2,k3⟩ := fill_spec hC (b := b) hz' u
      refine .inr ⟨hz,hz',h2.symm.trans ((congrArg Prod.fst hu).trans k2),?_⟩
      have := h3.symm.trans ((congrArg (view C A) hu).trans k3)
      exact (fillTo_zero (good_view hC hz)).symm.trans (this.trans (fillTo_zero (good_view hC hz')))
    · by_cases hz' : z' ∈ Good C A
      · rw [fill_off hC hz u] at hu
        exact absurd (hu ▸ (fill_spec hC hz' u).1) hz
      · rw [fill_off hC hz u,fill_off hC hz' u] at hu
        exact .inl hu
  · rintro (rfl | ⟨hz,hz',ho,hs⟩) v
    · rfl
    obtain ⟨h1,h2,h3⟩ := fill_spec hC (b := b) hz v
    obtain ⟨k1,k2,k3⟩ := fill_spec hC (b := b) hz' v
    refine faithful hC h1 k1 (h2.trans (ho.trans k2.symm)) ?_
    rw [h3,k3,ho]
    refine fillTo_congr fun w => ?_
    rw [← Cell.fill_twice b _ 0 w,show fillAt b (view C A z) 0 = _ from hs,Cell.fill_twice]

end TetrominoDeposition.Exchange.Ops
