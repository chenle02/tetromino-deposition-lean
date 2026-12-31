/-
Le Chen. T:sh-order, I13e–g. D1. Common records and the extent of the enlarged boxes.
Book, Chapter 20. Adapts Sh.AnchorCrossings.CoreData.
-/
module

public import TetrominoDeposition.Sh.UprightCrossings.Cover
public import TetrominoDeposition.Sh.UprightCrossings.Tube
public import TetrominoDeposition.Shells.Common.BandRead
public import TetrominoDeposition.Shells.Insertion.ReadMap

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Function
open scoped Classical
namespace TetrominoDeposition.Sh.Upright.Crossing
open Shells
open Cell (AxisZ Tag)
open Shells.Lines (Clock Datum Adds Agree Allowed)

open Variables (Scales)
open Diameter (Region)
open Filter
open scoped ENNReal

open Insertion (reader reader_extract)
open Lines (Coupled)
namespace Panels

variable {p : Panels} {c C δ : ℝ} {ι V : Type} [MeasurableSpace V] {Θ : Measure (ι → Clock)}
  [IsProbabilityMeasure Θ] {ν : Measure V} [IsProbabilityMeasure ν] {μ : Measure AxisZ}

lemma Fit.box_space (f : p.Fit c C δ) (j : ℕ) {i : ℤ} (hi : i ∈ p.grid) :
    (p.box j i 1).sites ⊆ p.core.sites := by
  have hu : |(i:ℝ)| ≤ (p.D*p.S.W p.r+2*p.w)/p.spacing := Diameter.grid_mem.mp hi
  rw [le_div_iff₀ f.space.1] at hu
  have ht : |(p.x i:ℝ)-p.z| ≤ p.D*p.S.W p.r+2*p.w := by
    simp only [x,Int.cast_add,Int.cast_mul,add_sub_cancel_left,abs_mul,abs_of_pos f.space.1]
    exact hu
  intro y hy
  change |(y:ℝ)-p.x i| ≤ p.Dbox*p.w+1 at hy
  change |(y:ℝ)-p.z| ≤ (p.D+1)*p.S.W p.r
  have hw := zero_le_one.trans f.hw
  have hn : (p.b.L+p.Dbox+p.D+1)*p.w ≤ 1/10*p.S.W p.r :=
    f.fit.trans (mul_le_mul_of_nonneg_right (by linarith [f.hδ]) f.hWr.le)
  linarith only [abs_sub_le (y:ℝ) (p.x i) p.z,hy,ht,f.hw,hn,f.hWr,
    mul_le_mul_of_nonneg_right f.hD hw,mul_le_mul_of_nonneg_right f.hL hw]

lemma Fit.region_sub (f : p.Fit c C δ) (b : p.Idx) :
    p.core.lo ≤ (p.region b).lo ∧ (p.region b).hi ≤ p.core.hi ∧
      (p.region b).sites ⊆ p.core.sites := by
  have h₀ : p.a ≤ p.face b.1 := le_add_of_nonneg_right
    (mul_nonneg (Nat.cast_nonneg _) f.hs.le)
  have h₁ := f.le_end b.1.isLt
  rw [face_succ] at h₁
  refine ⟨h₀.trans (le_add_of_nonneg_right (by have := f.hs; positivity)),?_,?_⟩
  · change p.face b.1+5*p.s/8 ≤ p.a+p.d*p.r
    linarith [f.hs]
  · intro y hy
    apply f.box_space b.1 b.2.1.2
    exact (show |(y:ℝ)-p.x b.2.1| ≤ p.Dbox*p.w+0 from hy).trans
      (add_le_add le_rfl zero_le_one)

def code (p : Panels) := Common.localCode reader p.a (p.d*p.r) p.z ((p.D+1)*p.S.W p.r)

omit [IsProbabilityMeasure Θ] in
lemma Fit.commonCodes [Fintype ι] (f : p.Fit c C δ) (hΘ : Coupled Θ μ p.core) :
    p.Cover Θ ν 0 (fun X _ => ∀ i j, p.code (X i).1 = p.code (X j).1) := by
  let E : Set (ι → Clock) := {X | ∀ i j, p.code (X i).1 = p.code (X j).1}
  have hb := mul_pos f.hd f.hr
  have hm : Measurable p.code := Common.local_meas reader_extract hb
  have ha : p.core.Local p.code := Common.local_agree reader_extract hb
  have he : MeasurableSet E := by
    have eq : E = ⋂ i, ⋂ j, {X | p.code (X i).1 = p.code (X j).1} := by
      ext X; simp [E]
    rw [eq]
    have hv (i : ι) : Measurable (fun X : ι → Clock => p.code (X i).1) :=
      hm.comp (measurable_subtypeVal.comp (measurable_pi_apply i))
    exact .iInter fun i => .iInter fun j => measurableSet_eq_fun (hv i) (hv j)
  refine Cover.first he ?_ ?_
  · intro X Y h
    have hh i := ha _ _ (X i).2 (Y i).2 (fun t ht z _ => h i t ht z trivial)
    exact forall_congr' fun i => forall_congr' fun j => by rw [hh i,hh j]
  · obtain ⟨θ,_,W,_,ρ,_,J,_,_,hJ,_,hj,h⟩ := hΘ.split
    change ∀ᵐ X ∂Θ, X ∈ E
    rw [← hj]
    apply (ae_map_iff hJ.aemeasurable he).mpr
    filter_upwards [h] with w hw i j
    exact (ha _ _ (J w i).2 w.1.2 (hw i).1).trans (ha _ _ (J w j).2 w.1.2 (hw j).1).symm

lemma Fit.core_agree (f : p.Fit c C δ) {X Y : Clock}
    (hx : p.input c X.1) (hy : p.input c Y.1) (h : p.code X.1 = p.code Y.1) :
    Agree p.core X.1 Y.1 := by
  intro t ht z hz
  change t ∈ Icc p.a (p.a+p.d*p.r) at ht
  rcases ht.1.eq_or_lt with he|hl
  · subst t
    have quiet (Z : AxisZ) (hZ : p.input c Z) : ¬ Launch Z p.a z := by
      simpa [face] using hZ.2.1 0 (Nat.zero_le _) z
    exact iff_of_false (quiet _ hx) (quiet _ hy)
  rcases ht.2.eq_or_lt with he|hr
  · rw [he,← face_end (p := p) f.hK]
    exact iff_of_false (hx.2.1 _ le_rfl z) (hy.2.1 _ le_rfl z)
  have hb := mul_pos f.hd f.hr
  have aux (Z : Clock) : Insertion.Added (p.a,0) (p.code Z.1) t z ↔ Launch Z.1 t z :=
    (Common.local_added reader_extract hb Z.2 t z).trans
      (and_iff_right ⟨hl,hr⟩ |>.trans (and_iff_right hz))
  rw [← aux X,← aux Y,h]

end Panels

end TetrominoDeposition.Sh.Upright.Crossing
