/- Le Chen. J3, Chapter 20. -/
module

public import TetrominoDeposition.Sh.Swap.MassProofCut
public import TetrominoDeposition.Sh.Swap.MassPartsTarget
public import TetrominoDeposition.Sh.VacancyCapReaders
public import TetrominoDeposition.Graphical.Depth
public import TetrominoDeposition.Exchange.TimesBulk
public import TetrominoDeposition.Cell.Sites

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

def clip (d : Cuts.Data) (L : ℝ) (m : Counts) (o : Cut) :=
  Vacancy.capped m d.T d.A d.right o L

def meet (d : Cuts.Data) (m : Counts) (o : Cut) := Vacancy.Y m d.T d.A d.right o

def Reads (d : Cuts.Data) (f : Counts → Cut → ℝ) : Prop :=
  ∀ i : ℤ, Vacancy.Version d.T (fun m s _ => f m (s,i))

lemma reads_meet (hv : AnchorVacancyLaws.{u}) (ht : 0 < d.T)
    (hs : Separated d.A d.right) : Reads d (meet d) := by
  intro i
  exact ((hv.2.1 _ ht _ _ hs).1.1 i).2.2.2.2.2.2.2.2

lemma inside_age (d : Cuts.Data) :
    ∀ᵐ o ∂cuts 1 d.T, o.1 ∈ Ioo 0 (d.T:ℝ) :=
  Measure.quasiMeasurePreserving_fst.ae (Measure.ae_smul_measure
    (ae_restrict_mem measurableSet_Ioo) _)

/-- The version reads both the site and age. Adapted from the cut-space argument of
CutMass/Integrals. -/
lemma reader {f : Counts → Cut → ℝ} (hf : Reads d f) :
    ∃ g : Cut × Counts → ℝ, Measurable g ∧ ∀ o : Cut, o.1 ∈ Ioo 0 (d.T:ℝ) →
      ∀ m, good m → g (o,m) = f m o := by
  choose g hg he using hf
  let h := fun t : ℤ × (Counts × ℝ × ℝ) => g t.1 t.2
  have hh : Measurable h := measurable_from_prod_countable_right hg
  refine ⟨fun p => h (p.1.2,p.2,p.1.1,0), hh.comp (by fun_prop),?_⟩
  exact fun o ho m hm => he o.2 m hm _ (Ioo_subset_Icc_self ho) 0

lemma eval_ae (hn : Clocks P N) {f : Counts → Cut → ℝ} {g : Cut × Counts → ℝ}
    (he : ∀ o : Cut, o.1 ∈ Ioo 0 (d.T:ℝ) → ∀ m, good m → g (o,m) = f m o) :
    (fun p : Cut × Ω => g (p.1,N p.2)) =ᵐ[(cuts 1 d.T).prod P]
      (fun p => f (N p.2) p.1) := by
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (inside_age d),
    Measure.quasiMeasurePreserving_snd.ae (depth_and_good hn).2] with p hp hm
  exact he _ hp _ hm

lemma clip_bounds (ht : 0 < d.T) (hs : Separated d.A d.right) (hl : 0 < L)
    {m : Counts} (hm : good m) {o : Cut} (ho : o.1 ∈ Ioo 0 (d.T:ℝ)) :
    clip d L m o ∈ Icc 0 (Vacancy.X m d.T d.A d.right o) := by
  have h := ((Vacancy.capReaders d.T ht _ _ hs L).2 hl m hm o ho).2
  exact ⟨h.1,h.2.trans (min_le_left _ _)⟩

lemma integrals (hv : AnchorVacancyLaws.{u}) (hn : Clocks P N)
    (ht : 0 < d.T) (hs : Separated d.A d.right) (hl : 0 < L) :
    let μ := (cuts 1 d.T).prod P
    Integrable (fun p => Vacancy.X (N p.2) d.T d.A d.right p.1) μ ∧
    Integrable (fun p => meet d (N p.2) p.1) μ ∧
    Integrable (fun p => clip d L (N p.2) p.1) μ := by
  obtain ⟨_,hx,hy⟩ := (hv.2.2 Ω P N hn _ ht).2 _ _ hs
  have hi := hx.2.2.2.1
  obtain ⟨g,hg,he⟩ := reader (f := clip d L) (d := d)
    (Vacancy.capReaders d.T ht _ _ hs L).1
  refine ⟨hi,hy.2.1,hi.mono' ((hg.comp (measurable_fst.prodMk
    (hn.1.comp measurable_snd))).aestronglyMeasurable.congr (eval_ae hn he)) ?_⟩
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (inside_age d),
    Measure.quasiMeasurePreserving_snd.ae (depth_and_good hn).2] with p hp hm
  have h := clip_bounds ht hs hl hm hp
  rw [Real.norm_eq_abs,abs_of_nonneg h.1]
  exact h.2

end Restore

end TetrominoDeposition.Sh.Swap
