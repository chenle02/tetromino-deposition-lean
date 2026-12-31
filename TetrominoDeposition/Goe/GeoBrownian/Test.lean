/- Le Chen. The compact variational test adapts Goe/StationaryBGrid 135–end to two
orientations and the geometric spatial units. -/
module

public import TetrominoDeposition.Goe.GeoBrownian.Envelope
public import TetrominoDeposition.Goe.GeoWalk.Lists
public import Mathlib.Topology.Order.ProjIcc

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Filter Set
open scoped Topology
namespace TetrominoDeposition.Goe.Geo.Tilt

abbrev Gap (R : ℝ) := Icc (-R) R
abbrev Patch (R : ℝ) := C(Gap R × Gap R, ℝ)

def price {R : ℝ} (rev : Bool) (I : Patch R) (X : C(ℝ,ℝ)) (y x : Gap R) :=
  if rev then -X x + I (y,x) else X x + I (x,y)

def Test (rev : Bool) (R ε : ℝ) (n : ℕ) (j : ℤ) (I : Patch R) (X : C(ℝ,ℝ)) (v : ℝ) : Prop :=
  ∃ hj : pos n j ∈ Icc (-R) R,
    (∀ i, ∀ hi : pos n i ∈ Icc (-R) R,
      price rev I X ⟨_,hj⟩ ⟨_,hi⟩ - ε ≤ v) ∧
    ∃ i, ∃ hi : pos n i ∈ Icc (-R) R, v ≤ price rev I X ⟨_,hj⟩ ⟨_,hi⟩ + ε

lemma sites (x : ℝ) : Tendsto (fun n => pos n (index n x)) atTop (𝓝 x) := by
  simp only [pos_eq]; exact index_limit _

lemma test_limit {n : ℕ → ℕ} (hn : Tendsto n atTop atTop)
    {R y z : ℝ} (hy : |y| < R) {I : ℕ → Patch R} {L : Patch R}
    {X : ℕ → C(ℝ, ℝ)} {b : C(ℝ, ℝ)} {v ε : ℕ → ℝ} {rev : Bool}
    (ht : Tendsto (fun k => (I k, X k)) atTop (𝓝 (L,b))) (hε : Tendsto ε atTop (𝓝 0))
    (he : ∀ k, Test rev R (ε k) (n k) (index (n k) y) (I k) (X k) (v k))
    (hub : ∀ x : Gap R, price rev L b ⟨y,abs_le.mp hy.le⟩ x ≤ z)
    (hlb : ∃ x : Gap R, |x.val| < R ∧ price rev L b ⟨y,abs_le.mp hy.le⟩ x = z) :
    Tendsto v atTop (𝓝 z) := by
  have hr : -R ≤ R := by linarith [abs_nonneg y]
  let r := projIcc (-R) R hr
  have cr : Continuous r := continuous_projIcc
  let a := fun k => pos (n k) (index (n k) y)
  let u := (L, b)
  let P := fun k => ((I k, X k), r (a k))
  let D : Gap R := ⟨y, abs_le.mp hy.le⟩
  have ha : Tendsto (fun k => r (a k)) atTop (𝓝 D) := by
    have hh := (cr.tendsto y).comp ((sites y).comp hn)
    rwa [show r y = D from projIcc_of_mem hr (abs_le.mp hy.le)] at hh
  have hP : Tendsto P atTop (𝓝 (u, D)) := ht.prodMk_nhds ha
  let score := fun p : (Patch R × C(ℝ, ℝ)) × Gap R => price rev p.1.1 p.1.2 p.2
  have cs : Continuous (Function.uncurry score) := by
    unfold score Function.uncurry price
    split <;> fun_prop
  obtain ⟨x, hx, heq⟩ := hlb
  have hsup : IsGreatest (score (u, D) '' univ) z :=
    ⟨⟨x, mem_univ _, heq⟩, fun _ ⟨x', _, he'⟩ => he' ▸ hub x'⟩
  have hU := ((isCompact_univ.continuous_sSup (f := score) cs).tendsto (u, D)).comp hP
  rw [hsup.csSup_eq] at hU
  let q := fun k => pos (n k) (index (n k) x)
  have hq : Tendsto (fun k => r (q k)) atTop (𝓝 x) := by
    have hh := (cr.tendsto x).comp ((sites x).comp hn)
    rwa [show r x = x from projIcc_val hr x] at hh
  have hL := (cs.tendsto ((u,D),x)).comp (hP.prodMk_nhds hq)
  rw [show Function.uncurry score ((u,D),x) = z from heq] at hL
  have h1 := hL.sub hε
  have h2 := hU.add hε
  rw [sub_zero] at h1
  rw [add_zero] at h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 h2 ?_ ?_
  · filter_upwards [((sites x).comp hn).abs.eventually_lt_const hx] with k hk
    obtain ⟨hj, lo, -⟩ := he k
    have hqk : q k ∈ Icc (-R) R := abs_le.mp hk.le
    change price rev (I k) (X k) (r (a k)) (r (q k)) - ε k ≤ v k
    rw [show r (q k) = _ from projIcc_of_mem hr hqk, show r (a k) = _ from projIcc_of_mem hr hj]
    exact lo _ hqk
  · filter_upwards with k
    obtain ⟨hj, _, i, hi, hu⟩ := he k
    refine hu.trans (add_le_add ?_ le_rfl)
    have hb := (isCompact_univ.image (show Continuous (score (P k)) from
      cs.comp (continuous_const.prodMk continuous_id))).bddAbove
    have h := le_csSup hb (mem_image_of_mem _ (mem_univ (⟨_, hi⟩ : Gap R)))
    change price rev (I k) (X k) (r (a k)) ⟨_,hi⟩ ≤ _ at h
    rw [show r (a k) = _ from projIcc_of_mem hr hj] at h
    exact h

end TetrominoDeposition.Goe.Geo.Tilt
