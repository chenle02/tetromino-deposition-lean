/- Le Chen. J3, Chapter 20. -/
module

public import TetrominoDeposition.Sh.Swap.MassProofLaw

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Filter Function
open scoped Classical ENNReal NNReal

namespace TetrominoDeposition.Sh.Swap

open Graphical Shells Anchor Exchange
open Shells.Variables (Scales radius side)

universe u

namespace Restore

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {d : Cuts.Data} {L : ℝ}

def specimen (t : Trial) (k : Bool) := data t.n t.B.ζ t.B.a (t.lists k)

def xpart (t : Trial) (k : Bool) (p : Cut × Clock) :=
  clip (specimen t k) t.L (counts p.2) p.1

def ypart (t : Trial) (k : Bool) (p : Cut × Clock) :=
  meet (specimen t k) (counts p.2) p.1

lemma experiment (hv : AnchorVacancyLaws.{u}) {t : Trial} (hm : t.M.Law)
    (ht : 0 < t.T) (hl : 0 < t.L) (ha : t.Allowed) (hn : Clocks P N) (k : Bool) :
    let μ := t.volume.prod t.M.μ
    let z := table P N t.B.b₀ t.n t.T t.B.ρ (t.lists k)
    Integrable (xpart t k) μ ∧ Integrable (ypart t k) μ ∧
    (∫ p, xpart t k p ∂μ) = z.bulkX ∧ (∫ p, ypart t k p ∂μ) = z.bulkY ∧
    ∀ᵐ p ∂μ, 0 ≤ xpart t k p ∧ 0 ≤ ypart t k p := by
  let d := specimen t k
  have hd : 0 < d.T := Real.toNNReal_pos.mpr ht
  have e : (d.T:ℝ) = t.T := Real.coe_toNNReal _ ht.le
  have hs : Separated d.A d.right := fun i _ => ((ha k).2 i).1
  obtain ⟨_,iy,ix⟩ := integrals hv hn hd hs hl
  have a := transfer (d := d) (f := clip d t.L) hm hn
    (Vacancy.capReaders d.T hd _ _ hs t.L).1 ix t.region
  have b := transfer hm hn (reads_meet hv hd hs) iy t.region
  dsimp only at a b
  rw [e] at a b
  refine ⟨a.1,b.1,a.2,b.2,?_⟩
  have := hm.1
  have h : ∀ᵐ o ∂t.volume, o.1 ∈ Ioo 0 (d.T:ℝ) := by
    have hh := inside_age d
    rw [e] at hh ⊢
    exact ae_restrict_of_ae hh
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae h,
    Measure.quasiMeasurePreserving_snd.ae (depth_and_good hm.2.1).2] with p hp hg
  exact ⟨(clip_bounds hd hs hl hg hp).1,((hv.2.1 _ hd _ _ hs).2 _ hg _ hp).2.1⟩

end Restore

namespace Supply
open Restore

theorem twoCopies : TwoCopies.{u} := by
  intro hv t hm ht hl ha Ω _ P _ N hn
  have := hm.1
  have := Restore.finite t
  obtain ⟨ix,iy,ex,ey,hf⟩ := experiment hv hm ht hl ha hn false
  obtain ⟨jx,jy,fx,fy,ht'⟩ := experiment hv hm ht hl ha hn true
  obtain ⟨im,em⟩ := product (ix.add iy) (jx.add jy)
  obtain ⟨ia,ea⟩ := product ix jy
  obtain ⟨ib,eb⟩ := product iy jx
  refine ⟨⟨inferInstance,?_,im,ia.sub ib⟩,?_,?_⟩
  · have h := (pair t.volume t.M.μ).quasiMeasurePreserving
    filter_upwards [h.snd.ae hf,h.fst.ae ht'] with x hx hy k
    cases k
    · exact hx
    · exact hy
  · rw [integral_add' ix iy,integral_add' jx jy,ex,ey,fx,fy] at em
    exact em
  · rw [ex,fy] at ea
    rw [ey,fx] at eb
    exact (integral_sub ia ib).trans (congrArg₂ (· - ·) ea eb)

end Supply

end TetrominoDeposition.Sh.Swap
