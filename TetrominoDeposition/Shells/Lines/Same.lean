/-
Le Chen. Coupled systems have the same clocks on the strip almost surely for their own
law. The equality of the codes of the strip is a measurable condition. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Lines.Supply

@[expose] public section
noncomputable section

open MeasureTheory Set Function
open scoped ENNReal

namespace TetrominoDeposition.Shells.Lines

open Cell (AxisZ Tag)
open Diameter (Region)
open Insertion

universe v

variable {read : Reader} {lo hi W : ℝ} {X Y : Clock}

/-- The strip as one band. -/
def whole (lo hi W : ℝ) : Band := ⟨hi-lo,Finset.Icc ⌈-W⌉ ⌊W⌋⟩

theorem whole_mem {i : ℤ} : i-0 ∈ (whole lo hi W).sites ↔ i ∈ siteWindow 0 W := by
  change i-0 ∈ Finset.Icc ⌈-W⌉ ⌊W⌋ ↔ |(i:ℝ)-0| ≤ W
  rw [sub_zero,sub_zero,Finset.mem_Icc,Int.ceil_le,Int.le_floor,abs_le]

theorem whole_inside {t : ℝ} {i : ℤ} : Insertion.Inside (whole lo hi W) (lo,0) t i ↔
    t ∈ Ioo lo hi ∧ i ∈ siteWindow 0 W := by
  have : lo+(whole lo hi W).span = hi := add_sub_cancel lo hi
  change t ∈ Ioo lo (lo+(whole lo hi W).span) ∧ i-0 ∈ (whole lo hi W).sites ↔ _
  rw [this,whole_mem]

/-- Equal codes and quiet faces give equal launches, and conversely. -/
theorem codes_agree (he : Extraction read) (h : lo < hi)
    (hX : ∀ z, ¬ Launch X.1 lo z ∧ ¬ Launch X.1 hi z)
    (hY : ∀ z, ¬ Launch Y.1 lo z ∧ ¬ Launch Y.1 hi z) :
    Agree (Region.mk lo hi (siteWindow 0 W)) X.1 Y.1 ↔
      read (whole lo hi W) (lo,0) X.1 = read (whole lo hi W) (lo,0) Y.1 := by
  have hb : 0 < (whole lo hi W).span := sub_pos.mpr h
  have hp := (he (whole lo hi W) hb).2 (lo,0)
  constructor
  · intro hA
    refine Common.proper_ext (hp X.1 X.2).1 (hp Y.1 Y.2).1 fun t z => ?_
    have hg (Z : Clock) : Holds (read (whole lo hi W) (lo,0) Z.1) t z ↔
        Added (lo,0) (read (whole lo hi W) (lo,0) Z.1) (t+lo) (z.1+0,z.2) := by
      simp only [Added,add_sub_cancel_right]
    rw [hg X,hg Y,Split.added_read he hb X.2,Split.added_read he hb Y.2]
    refine and_congr_right fun hi' => ?_
    have := whole_inside.mp hi'
    exact hA _ (Ioo_subset_Icc_self this.1) _ this.2
  · intro hc t ht z hz
    rcases eq_or_lt_of_le ht.1 with h₁ | h₁
    · change lo = t at h₁
      subst h₁
      exact iff_of_false (hX z).1 (hY z).1
    rcases eq_or_lt_of_le ht.2 with h₂ | h₂
    · change t = hi at h₂
      subst h₂
      exact iff_of_false (hX z).2 (hY z).2
    have hin : Insertion.Inside (whole lo hi W) (lo,0) t z.1 := whole_inside.mpr ⟨⟨h₁,h₂⟩,hz⟩
    have e₁ := Split.added_read he hb X.2 (o := (lo,0)) (t := t) (z := z)
    have e₂ := Split.added_read he hb Y.2 (o := (lo,0)) (t := t) (z := z)
    rw [hc] at e₁
    exact ⟨fun hx => (e₂.mp (e₁.mpr ⟨hin,hx⟩)).2,fun hy => (e₁.mp (e₂.mpr ⟨hin,hy⟩)).2⟩

theorem same_clocks {Ω : Type v} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {f : Ω → AxisZ} (hf : Measurable f)
    (hq : ∀ b, ∀ᵐ ω ∂P, RegularAxis (f ω) ∧ ∀ z, ¬ Launch (f ω) b z) (he : Extraction read) :
    SameClocks (P.map f) := by
  intro ι _ Θ lo hi W h hΘ
  obtain ⟨θ,_,V,_,ν,_,J,E,hθ,hJ,-,hm,ha⟩ := hΘ.split
  have hb : 0 < (whole lo hi W).span := sub_pos.mpr h
  have hrm : Measurable (read (whole lo hi W) (lo,0)) :=
    (he (whole lo hi W) hb).1.comp (measurable_const.prodMk measurable_id)
  let M : Set (ι → Clock) := {Z | ∀ i j,
    read (whole lo hi W) (lo,0) (Z i).1 = read (whole lo hi W) (lo,0) (Z j).1}
  have hv (i : ι) : Measurable (fun Z : ι → Clock => (Z i).1) :=
    measurable_subtypeVal.comp (measurable_pi_apply i)
  have hM : MeasurableSet M := by
    have : M = ⋂ i, ⋂ j, {Z | read (whole lo hi W) (lo,0) (Z i).1 =
        read (whole lo hi W) (lo,0) (Z j).1} := by
      ext Z; simp [M]
    rw [this]
    exact .iInter fun i => .iInter fun j =>
      measurableSet_eq_fun (hrm.comp (hv i)) (hrm.comp (hv j))
  have hquiet (b : ℝ) : ∀ᵐ Z ∂Θ, ∀ i, ∀ z, ¬ Launch (Z i).1 b z := by
    refine ae_all_iff.mpr fun i => ?_
    have h₁ : ∀ᵐ X ∂P.map f, Still read b X :=
      (ae_map_iff hf.aemeasurable (still_meas he b)).mpr (by
        filter_upwards [hq b] with ω hω using (still_iff he hω.1).mpr hω.2)
    rw [← hΘ.marginal i] at h₁
    filter_upwards [ae_of_ae_map (hv i).aemeasurable h₁] with Z hZ
    exact (still_iff he (Z i).2).mp hZ
  have hface := (hquiet lo).and (hquiet hi)
  have hall : ∀ᵐ w ∂θ.prod ν, J w ∈ M := by
    have h₁ := hface
    rw [← hm] at h₁
    filter_upwards [ha,ae_of_ae_map hJ.aemeasurable h₁] with w hw hz i j
    refine (codes_agree he h (fun z => ⟨hz.1 i z,hz.2 i z⟩)
      fun z => ⟨hz.1 j z,hz.2 j z⟩).mp fun t ht z hin => ?_
    exact ((hw i).1 t ht z hin).trans ((hw j).1 t ht z hin).symm
  have hcode : ∀ᵐ Z ∂Θ, Z ∈ M := by
    rw [← hm]
    exact (ae_map_iff hJ.aemeasurable hM).mpr hall
  filter_upwards [hcode,hface] with Z hZ hz i j
  exact (codes_agree he h (fun z => ⟨hz.1 i z,hz.2 i z⟩)
    fun z => ⟨hz.1 j z,hz.2 j z⟩).mpr (hZ i j)

/-- X09, P:tt-lines. -/
theorem linesSupply : LinesSupply.{v} := by
  intro α hα Ω _ P _ N B hm h f R u S hS hcost hgain
  have hs := Cell.stored_meas hm
  have hf : Measurable f := hs.prodMap hs
  obtain ⟨read,he,-⟩ := translatedInsertion.{v}
  have hq := AxisShift.quiet_pair hm
  exact supply hf hq (fun X _ => CuttingPlanarity.cutting X) hS hcost
    (singleSupply α hα Ω P N B hm S hS hgain) (same_clocks hf hq he)

end TetrominoDeposition.Shells.Lines
