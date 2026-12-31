/-
Le Chen. T:sh-order, I14e. J2 of L:sh-i14. A matched radius gives an attempt, and an
attempt preserves the pair. Book, Chapter 20. Follows Sh/Swap/{Candidate,Renew,Almost} of the
square.
-/
module

public import TetrominoDeposition.Sh.UprightCreationProofTests

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Filter Function
open scoped Classical ENNReal NNReal

namespace TetrominoDeposition.Sh.Upright.Matching

open Shells
open Exchange (Clock Pairs Cut)
open Exchange.Radii (conull_meas)
open Shells.Variables (radius side)
open Swap (Changes ChangesAt)

variable {t : Swap.Trial} {R : Type} [MeasurableSpace R] {κ : Measure R}
  {c : Changes R} {C p : ℝ} {j i b : ℕ} {x y : Pairs} {G : Set Pairs}

lemma safe_of_match (hg : t.B.Geometry) (hU : t.B.ShellInput t.M)
    (op : Exchange.Operations t.M.C t.T G (t.M.swap t.T) (t.M.fill t.T))
    (hd : t.covers j) (hs : x ∈ t.shells j) (hn : t.Near j y x)
    (hx : t.Filled j x) (hy : t.Filled j y)
    (h : ∀ᵐ f ∂t.M.fresh, (patch t j).fill x f ∈ t.shells j →
      let u := (patch t j).fill y f
      ∀ k l, Works t j (assigned t j u k l) ∧
        Arrays (windows t.B j) (original t x l) (assigned t j u k l)) :
    y ∈ Ordered.safe t.M.fresh (patch t j) := by
  apply measure_eq_zero_iff_ae_notMem.mpr
  filter_upwards [Swap.Trial.shell_refill hg hU op hd hs hn hx hy,h] with f hf h' hbad
  have hh := h' (hf hbad.1)
  exact hbad.2 fun l => ⟨fun k => (hh k l).1,Arrays.relative (hh true l).2 (hh false l).2⟩

lemma candidate (hg : t.B.Geometry) (hU : t.B.ShellInput t.M)
    (op : Exchange.Operations t.M.C t.T G (t.M.swap t.T) (t.M.fill t.T))
    (hc : ChangesAt t.B t.M t.n κ c C) (hp : 0 < p)
    (hd : t.covers j) (hj : j ∈ t.indices)
    (hr : RegularInput t κ c x) (hs : x ∈ t.shells j)
    (ht : t.lenses x ∈ t.trust κ c p b j)
    {H : Set R} (hH : ENNReal.ofReal p ≤ κ H)
    (h : ∀ a ∈ H, let y := t.change c j x a
      diagonal t j x y ∧ ∀ᵐ f ∂t.M.fresh, (patch t j).fill x f ∈ t.shells j →
        let u := (patch t j).fill y f
        ∀ k l, Works t j (assigned t j u k l) ∧
          Arrays (windows t.B j) (original t x l) (assigned t j u k l)) :
    x ∈ attempt t κ c p b j := by
  have hguard : x ∈ t.guard b j := by rw [Swap.Trial.guard_eq]; exact ht.1
  refine ⟨⟨hs,hguard⟩,?_⟩
  let missed := {a | Exchange.values (c j (t.lenses x) a) ∉ t.strips b j}
  let S := {a | (x,a) ∈ passes t c b j}
  have hle : κ H ≤ κ (S ∪ missed) := by
    apply measure_mono_ae
    filter_upwards [hr.changes j hj] with a ha hm
    by_cases hv : Exchange.values (c j (t.lenses x) a) ∈ t.strips b j
    · have hy : t.change c j x a ∈ t.guard b j := by
        rw [Swap.Trial.guard_eq]
        rw [← ha.1.2] at hv
        exact hv
      have hsafe := safe_of_match hg hU op hd hs (Swap.Trial.near_change hc hj ha.1)
        (hr.typical.fill j) (ha.2.fill j) (h a hm).2
      exact Or.inl ⟨hsafe,hy,(h a hm).1⟩
    exact Or.inr hv
  apply ENNReal.le_of_add_le_add_right (ENNReal.ofReal_ne_top (r := p/2))
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),add_halves]
  exact hH.trans (hle.trans ((measure_union_le _ _).trans (add_le_add le_rfl ht.2)))

lemma pass_preserves {g : ℝ → ℝ} (hcmp : Windows.Comparison) (hp : t.B.S.Physical g)
    (hg : t.B.Geometry) (hU : t.B.ShellInput t.M)
    (op : Exchange.Operations t.M.C t.T G (t.M.swap t.T) (t.M.fill t.T))
    (hc : ChangesAt t.B t.M t.n κ c C) (hb : 2 / (2:ℝ)^b ≤ t.B.h)
    (hd : ∀ i ∈ t.indices, t.covers i) (hj : j ∈ t.indices)
    (hx : t.InteriorCuts x) (hr : RegularInput t κ c x)
    (hw : ∀ k, Works t j (original t x k)) (hs : x ∈ t.shells j)
    (gx : x ∈ t.guard b j) {a : R} (h : (x,a) ∈ passes t c b j)
    (ha : t.exactAt c j x a) (hy : RegularInput t κ c (t.change c j x a)) :
    preserves t κ c p b j x (t.change c j x a) := by
  have hn := Swap.Trial.near_change hc hj ha
  unfold Swap.Trial.shells at hs
  rw [(hU.1.split _ hg.1 _ _ t.B.h j).2.2.2.2] at hs
  have hgood : t.change c j x a ∈ success t j :=
    ⟨Swap.Trial.inner_near hg (fun k r z hr => (hn k r z hr).symm) hs.1,h.1⟩
  have he := same_weight hcmp hg hr.typical.pure hy.typical.pure hn hw
    (hy.typical.joint j hgood) h.2.2
  exact ⟨hgood,by simp only [Ordered.mass,he],fun i hi hji =>
    earlier hp hg hU op hc hb hd hj hx ha hr.typical.pure hy.typical.pure gx h.2.1 hi hji
      ((hr.changes i hi).mono fun _ hv => ⟨hv.1,hv.2.pure⟩)
      ((hy.changes i hi).mono fun _ hv => ⟨hv.1,hv.2.pure⟩)⟩

lemma preserve_set [IsProbabilityMeasure κ] {P : Measure Pairs} {g : ℝ → ℝ}
    (hcmp : Windows.Comparison) (hp : t.B.S.Physical g) (hM : t.M.Law)
    (hg : t.B.Geometry) (hU : t.B.ShellInput t.M)
    (op : Exchange.Operations t.M.C t.T G (t.M.swap t.T) (t.M.fill t.T))
    (hf : Ordered.FixedLaws P t.M.fresh (weights t) (patch t j))
    (hc : ChangesAt t.B t.M t.n κ c C) (hb : 2 / (2:ℝ)^b ≤ t.B.h)
    (hd : ∀ i ∈ t.indices, t.covers i) (hj : j ∈ t.indices)
    (hx : t.InteriorCuts x) (hr : RegularInput t κ c x)
    (hr' : ∀ᵐ a ∂κ, RegularInput t κ c (t.change c j x a))
    (hw : ∀ k, Works t j (original t x k)) (h : x ∈ attempt t κ c p b j) :
    ∃ H : Set R, MeasurableSet H ∧ ENNReal.ofReal (p/2) ≤ κ H ∧
      ∀ a ∈ H, preserves t κ c p b j x (t.change c j x a) := by
  obtain ⟨Z,hZ,hz,h'⟩ := conull_meas ((hr.changes j hj).and hr')
  let S := {a | (x,a) ∈ passes t c b j}
  have hs : MeasurableSet S := measurable_prodMk_left (passes_meas hM hg hU hf hc hj b)
  refine ⟨S ∩ Z,hs.inter hZ,?_,fun a ha => pass_preserves hcmp hp hg hU op hc hb hd
    hj hx hr hw h.1.1 h.1.2 ha.1 (h' a ha.2).1.1 (h' a ha.2).2⟩
  exact le_trans (show ENNReal.ofReal (p/2) ≤ κ S from h.2)
    (measure_mono_ae (hz.mono fun _ ha hS => ⟨hS,ha⟩))

end TetrominoDeposition.Sh.Upright.Matching
