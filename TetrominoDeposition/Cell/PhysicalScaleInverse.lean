/-
Le Chen. The inverse scale argument X(t) solving g(X) = 1/t with g(x) = x κ(x). Book, Chapters
15 and 17.
-/
module

public import TetrominoDeposition.Cell.PhysicalScaleKappa
public import Mathlib.Topology.Order.IntermediateValue

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology

namespace TetrominoDeposition.Cell

open Graphical Shells.Variables

namespace PhysicalScale

lemma scaleProd_pos {v : ℝ → ℝ} (hpos : StrictSpeedGain v)
    {x : ℝ} (hx : 0 < x) : 0 < x * kappa v x :=
  mul_pos hx (hpos x hx)

/-- Every positive value c is a value of x * κ(x) at some x > 0. -/
lemma exists_scaleProd_eq {v : ℝ → ℝ} (hv : ConvexOn ℝ Set.univ v)
    (hcont : Continuous (kappa v)) (hpos : StrictSpeedGain v)
    {c : ℝ} (hc : 0 < c) : ∃ x, 0 < x ∧ x * kappa v x = c := by
  have hlim0 := scaleProd_tendsto_zero hcont
  have hlimtop := scaleProd_tendsto_atTop hv hpos
  have hUb : ∀ᶠ x in atTop, c < x * kappa v x := hlimtop.eventually_gt_atTop c
  obtain ⟨b, hgb, hb1⟩ := (hUb.and (eventually_gt_atTop (1 : ℝ))).exists
  have hb0 : 0 < b := lt_trans one_pos hb1
  have hA : ∀ᶠ x in 𝓝[>] (0 : ℝ), x * kappa v x < c := (tendsto_order.1 hlim0).2 c hc
  have hB : ∀ᶠ x in 𝓝[>] (0 : ℝ), x ∈ Set.Ioi (0 : ℝ) := self_mem_nhdsWithin
  have hC : ∀ᶠ x in 𝓝[>] (0 : ℝ), x ∈ Set.Iio b :=
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hb0)
  have hD : ∀ᶠ x in 𝓝[>] (0 : ℝ), x * kappa v x < c ∧ 0 < x ∧ x < b := by
    filter_upwards [hA, hB, hC] with x h1 h2 h3
    exact ⟨h1, h2, h3⟩
  obtain ⟨a, hga, ha0, hab⟩ := hD.exists
  have hgcont : ContinuousOn (fun x => x * kappa v x) (Set.Icc a b) :=
    (continuous_id.mul hcont).continuousOn.mono
      (fun x hx => Set.mem_Ioi.mpr (lt_of_lt_of_le ha0 (Set.mem_Icc.mp hx).1))
  have hmem : c ∈ Set.Ioo (a * kappa v a) (b * kappa v b) := ⟨hga, hgb⟩
  obtain ⟨x, hx, hxg⟩ := intermediate_value_Ioo hab.le hgcont hmem
  exact ⟨x, lt_trans ha0 hx.1, hxg⟩

lemma scaleProd_injOn {v : ℝ → ℝ} (hv : ConvexOn ℝ Set.univ v)
    (hpos : StrictSpeedGain v) :
    Set.InjOn (fun x => x * kappa v x) (Set.Ioi 0) :=
  (scaleProd_strictMonoOn hv hpos).injOn

/-- The solution x > 0 of x κ(x) = 1/t, defined for all real t by sSup. -/
def invArg (v : ℝ → ℝ) (t : ℝ) : ℝ :=
  sSup {x ∈ Set.Ioi (0 : ℝ) | x * kappa v x = 1 / t}

lemma invArg_eq_of_spec {v : ℝ → ℝ} (hv : ConvexOn ℝ Set.univ v)
    (hpos : StrictSpeedGain v) {t z : ℝ} (hz0 : 0 < z)
    (hzg : z * kappa v z = 1 / t) : invArg v t = z := by
  have hsub : {x ∈ Set.Ioi (0 : ℝ) | x * kappa v x = 1 / t} = {z} := by
    apply Set.ext
    intro y
    constructor
    · rintro ⟨hy0, hyg⟩
      exact Set.mem_singleton_iff.mpr
        (scaleProd_injOn hv hpos hy0 hz0 (hyg.trans hzg.symm))
    · intro hy
      rw [Set.mem_singleton_iff.mp hy]
      exact ⟨hz0, hzg⟩
  unfold invArg
  rw [hsub, csSup_singleton]

lemma invArg_spec {v : ℝ → ℝ} (hv : ConvexOn ℝ Set.univ v)
    (hcont : Continuous (kappa v)) (hpos : StrictSpeedGain v)
    {t : ℝ} (ht : 0 < t) :
    0 < invArg v t ∧ invArg v t * kappa v (invArg v t) = 1 / t := by
  obtain ⟨z, hz0, hzg⟩ := exists_scaleProd_eq hv hcont hpos (one_div_pos.mpr ht)
  have heq : invArg v t = z := invArg_eq_of_spec hv hpos hz0 hzg
  rw [heq]
  exact ⟨hz0, hzg⟩

lemma invArg_pos {v : ℝ → ℝ} (hv : ConvexOn ℝ Set.univ v)
    (hcont : Continuous (kappa v)) (hpos : StrictSpeedGain v)
    {t : ℝ} (ht : 0 < t) : 0 < invArg v t :=
  (invArg_spec hv hcont hpos ht).1

lemma invArg_strictAntiOn {v : ℝ → ℝ} (hv : ConvexOn ℝ Set.univ v)
    (hcont : Continuous (kappa v)) (hpos : StrictSpeedGain v) :
    StrictAntiOn (invArg v) (Set.Ioi 0) := by
  intro s hs t ht hst
  have hXsp := invArg_pos hv hcont hpos hs
  have hXtp := invArg_pos hv hcont hpos ht
  have h1 : 1 / t < 1 / s := one_div_lt_one_div_of_lt hs hst
  have hg : invArg v t * kappa v (invArg v t) <
      invArg v s * kappa v (invArg v s) := by
    rw [(invArg_spec hv hcont hpos ht).2, (invArg_spec hv hcont hpos hs).2]
    exact h1
  by_contra hle
  have hle' : invArg v s ≤ invArg v t := le_of_not_gt hle
  have hm := (scaleProd_strictMonoOn hv hpos).monotoneOn
    (a := invArg v s) (b := invArg v t) hXsp hXtp hle'
  linarith

/-- Order isomorphism of (0, ∞) given by x ↦ x κ(x). -/
def gOrderIso {v : ℝ → ℝ} (hv : ConvexOn ℝ Set.univ v)
    (hcont : Continuous (kappa v)) (hpos : StrictSpeedGain v) :
    Set.Ioi (0 : ℝ) ≃o Set.Ioi (0 : ℝ) where
  toFun x := ⟨x.1 * kappa v x.1, scaleProd_pos hpos x.2⟩
  invFun y := ⟨invArg v (1 / y.1), invArg_pos hv hcont hpos (one_div_pos.mpr y.2)⟩
  left_inv x := Subtype.ext (by
    exact invArg_eq_of_spec hv hpos x.2 (by simp))
  right_inv y := Subtype.ext (by
    simpa using (invArg_spec hv hcont hpos (one_div_pos.mpr y.2)).2)
  map_rel_iff' := by
    intro x y
    exact (scaleProd_strictMonoOn hv hpos).le_iff_le x.2 y.2

lemma invArg_continuousOn {v : ℝ → ℝ} (hv : ConvexOn ℝ Set.univ v)
    (hcont : Continuous (kappa v)) (hpos : StrictSpeedGain v) :
    ContinuousOn (invArg v) (Set.Ioi 0) := by
  rw [continuousOn_iff_continuous_domRestrict]
  have heq : (Set.Ioi (0 : ℝ)).domRestrict (invArg v) =
      (fun y : Set.Ioi (0 : ℝ) => invArg v (1 / (y : ℝ))) ∘
        (fun t : Set.Ioi (0 : ℝ) => (⟨1 / (t : ℝ), one_div_pos.mpr t.2⟩ : Set.Ioi (0 : ℝ))) := by
    funext t
    simp [Set.domRestrict]
  rw [heq]
  have hinner : Continuous (fun t : Set.Ioi (0 : ℝ) =>
      (⟨1 / (t : ℝ), one_div_pos.mpr t.2⟩ : Set.Ioi (0 : ℝ))) := by
    apply Continuous.subtype_mk
    exact continuous_const.div continuous_subtypeVal (fun t => ne_of_gt t.2)
  have houter : Continuous (fun y : Set.Ioi (0 : ℝ) => invArg v (1 / (y : ℝ))) := by
    have h1 : Continuous (fun y : Set.Ioi (0 : ℝ) =>
        ((gOrderIso hv hcont hpos).invFun y : ℝ)) :=
      continuous_subtypeVal.comp (OrderIso.continuous (gOrderIso hv hcont hpos).symm)
    exact h1
  exact houter.comp hinner

end PhysicalScale

end TetrominoDeposition.Cell
