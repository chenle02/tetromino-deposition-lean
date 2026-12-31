/-
Le Chen. T:sh-order, I14f. J3 of L:sh-i14. The ordered product of two experiments. Its
integrals are the products of the four bulk masses, on any realization of the clocks. Book,
Chapter 20. The two product lemmas follow Sh/Swap/MassProofLaw of SQ2.
-/
module

public import TetrominoDeposition.Sh.UprightExchangeProofRow
public import TetrominoDeposition.Sh.UprightExchangeProofBlocks
public import TetrominoDeposition.Exchange.TimesCuts
public import TetrominoDeposition.Ordered.Rearrange

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Set Filter Function
open scoped ENNReal NNReal Classical

namespace TetrominoDeposition.Sh.Upright.Matching.Supply

open Graphical (Counts Time Clocks good)
open Exchange (Cut Clock cuts bulk bulk_meas)

universe u

lemma finite (t : Swap.Trial) : IsFiniteMeasure t.volume := by
  constructor
  rw [Swap.Trial.volume,Measure.restrict_apply_univ]
  have h := Exchange.cuts_sites (α := 1) (N := t.T) (r := (t.n:ℝ) ^ (4:ℝ)) (by positivity)
  exact ((measure_mono (fun o (ho : o ∈ t.region) => ho.2.2)).trans h).trans_lt (by finiteness)

section Product

variable {τ : Measure Cut} {Q : Measure Clock} [IsFiniteMeasure τ] [IsProbabilityMeasure Q]

lemma pair (τ : Measure Cut) (Q : Measure Clock) [IsFiniteMeasure τ] [IsProbabilityMeasure Q] :
    MeasurePreserving Ordered.rearrange (Ordered.jointLaw τ Q) ((τ.prod Q).prod (τ.prod Q)) := by
  have h1 := measurePreserving_prodAssoc τ τ (Q.prod Q)
  have h2 := MeasurePreserving.symm _ (measurePreserving_prodAssoc τ Q Q)
  have hs : MeasurePreserving Prod.swap (τ.prod Q) (Q.prod τ) := Measure.measurePreserving_swap
  have h3 := hs.prod (MeasurePreserving.id Q)
  have h4 := measurePreserving_prodAssoc Q τ Q
  have h5 := MeasurePreserving.symm _ (measurePreserving_prodAssoc τ Q (τ.prod Q))
  exact h5.comp (((MeasurePreserving.id τ).prod (h4.comp (h3.comp h2))).comp h1)

lemma product {f g : Cut × Clock → ℝ} (hf : Integrable f (τ.prod Q))
    (hg : Integrable g (τ.prod Q)) :
    Integrable (fun z => f (Ordered.rearrange z).2 * g (Ordered.rearrange z).1)
      (Ordered.jointLaw τ Q) ∧
    (∫ z, f (Ordered.rearrange z).2 * g (Ordered.rearrange z).1 ∂Ordered.jointLaw τ Q) =
      (∫ x, f x ∂τ.prod Q) * ∫ x, g x ∂τ.prod Q := by
  have hp := (Measure.measurePreserving_swap (μ := τ.prod Q) (ν := τ.prod Q)).comp (pair τ Q)
  have hi := hf.mul_prod hg
  refine ⟨hp.integrable_comp_of_integrable hi, ?_⟩
  have hm := hi.aestronglyMeasurable
  rw [← hp.map_eq] at hm
  exact (integral_map hp.aemeasurable hm).symm.trans (by rw [hp.map_eq,integral_prod_mul])

end Product

/-- The two weights of one copy, at one cut and one clock. -/
def xpart (t : Swap.Trial) (k : Bool) (p : Cut × Clock) : ℝ :=
  Windows.capped (Refill.system (data t k) (Swap.counts p.2) p.1) t.L

def ypart (t : Swap.Trial) (k : Bool) (p : Cut × Clock) : ℝ :=
  Windows.meeting (Refill.system (data t k) (Swap.counts p.2) p.1)

/-- The capped weight of a system is the capped price at its cut. -/
lemma capped_kept (U : PriceUnits) (d : Cuts.Data) {L : ℝ} (hL : 0 < L) {m : Counts}
    (hm : good m) {o : Cut} (ho : o.1 ∈ Ioo 0 (d.H : ℝ)) :
    Windows.capped (Refill.system d m o) L = kept d L m o := by
  have hh := (U _ hm _ _ (cut_time ho) d.list o).2.2.2 L hL
  simp only [Windows.capped,Refill.system,Exchange.System.rest,Real.toNNReal_coe]
  exact hh

lemma meeting_meet (d : Cuts.Data) (m : Counts) (o : Cut) :
    Windows.meeting (Refill.system d m o) = meet d m o := by
  simp only [Windows.meeting,Refill.system,Real.toNNReal_coe]
  rfl

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {t : Swap.Trial}

/-- One copy of the trial has the bulk masses of its list. -/
lemma experiment (U : PriceUnits) (hM : t.M.Law) (hT : 0 < t.T) (hL : 0 < t.L)
    (hN : Clocks P N) (k : Bool) (h : Fields P N (data t k) t.L) :
    let μ := t.volume.prod t.M.μ
    let z := table P N (data t k) t.B.ρ t.L
    Integrable (xpart t k) μ ∧ Integrable (ypart t k) μ ∧
    (∫ p, xpart t k p ∂μ) = z.bulkX ∧ (∫ p, ypart t k p ∂μ) = z.bulkY ∧
    ∀ᵐ p ∂μ, 0 ≤ xpart t k p ∧ 0 ≤ ypart t k p := by
  let d := data t k
  have := hM.1
  have := finite t
  have e : (d.H:ℝ) = t.T := Real.coe_toNNReal _ hT.le
  have hH : 0 < (d.H:ℝ) := e ▸ hT
  obtain ⟨μ,_,x,c,y,hm,hx,hc,hy,hR⟩ := versions U hM.2.1 d hH hL
  obtain ⟨f,hf,hf'⟩ := pull hN hm hR
  obtain ⟨g,hg,hg'⟩ := pull hM.2.1 hm hR
  have hV : t.volume = (cuts 1 (d.H:ℝ)).restrict (bulk d.n d.H t.B.ρ) := by
    rw [e]
    rfl
  have a₁ := transfer hf hc (F := fun p => kept d t.L (N p.2) p.1)
    (hf'.mono fun ω h => h.kept) (bulk d.n d.H t.B.ρ)
  have a₂ := transfer hf hy (F := fun p => meet d (N p.2) p.1)
    (hf'.mono fun ω h => h.meet) (bulk d.n d.H t.B.ρ)
  have b₁ := transfer hg hc (F := xpart t k) (hg'.mono fun ω h o ho =>
    (h.kept o ho).trans (capped_kept U d hL h.good ho).symm) (bulk d.n d.H t.B.ρ)
  have b₂ := transfer hg hy (F := ypart t k) (hg'.mono fun ω h o ho =>
    (h.meet o ho).trans (meeting_meet d _ _).symm) (bulk d.n d.H t.B.ρ)
  dsimp only at a₁ a₂ b₁ b₂ ⊢
  rw [← hV] at a₁ a₂ b₁ b₂
  have le : t.volume.prod P ≤ (cuts 1 (d.H:ℝ)).prod P := by
    rw [hV]
    exact Measure.prod_mono Measure.restrict_le_self le_rfl
  have i₁ := h.kept.mono_measure le
  have i₂ := h.meet.mono_measure le
  refine ⟨b₁.1.mpr (a₁.1.mp i₁),b₂.1.mpr (a₂.1.mp i₂),?_,?_,?_⟩
  · rw [b₁.2,← a₁.2,integral_prod _ i₁,hV]
    rfl
  · rw [b₂.2,← a₂.2,integral_prod _ i₂,hV]
    rfl
  · have ho : ∀ᵐ o ∂t.volume, o.1 ∈ Ioo 0 (d.H:ℝ) := by
      rw [hV]
      exact ae_restrict_of_ae (inside_age _)
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae ho,
      Measure.quasiMeasurePreserving_snd.ae hg'] with p hp hr
    have hn := hr.range p.1
    rw [hr.kept _ hp,hr.meet _ hp] at hn
    unfold xpart ypart
    rw [capped_kept U d hL hr.good hp,meeting_meet]
    exact ⟨hn.1,hn.2.2⟩

/-- The sign is false then true, as in Ordered.signed. -/
lemma two_copies (U : PriceUnits) (hM : t.M.Law) (hT : 0 < t.T) (hL : 0 < t.L)
    (hN : Clocks P N) (h : ∀ k, Fields P N (data t k) t.L) :
    let z := table P N (data t false) t.B.ρ t.L
    let w := table P N (data t true) t.B.ρ t.L
    Regular t ∧
    (∫ x, Ordered.mass (weights t) x ∂t.law) =
      (z.bulkX + z.bulkY) * (w.bulkX + w.bulkY) ∧
    (∫ x, Ordered.signed (weights t) x ∂t.law) =
      z.bulkX * w.bulkY - z.bulkY * w.bulkX := by
  have := hM.1
  have := finite t
  obtain ⟨ix,iy,ex,ey,hf⟩ := experiment U hM hT hL hN false (h _)
  obtain ⟨jx,jy,fx,fy,ht'⟩ := experiment U hM hT hL hN true (h _)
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

end TetrominoDeposition.Sh.Upright.Matching.Supply
