/- Le Chen. X1b. The missing offers and their integrated score, Chapter 20. -/
module

public import TetrominoDeposition.Sh.VacancyLaws.Trial

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped Classical

namespace TetrominoDeposition.Sh.Vacancy
open Graphical Shells Anchor

open Exchange.PriceIdentity MeasureTheory
namespace Observe

variable {E : Type*} [MeasurableSpace E] {G : Set E}

variable {T : Time} {A B : Sources}
abbrev priceArg (z : Trial) := z.2.2
lemma measurable_price : Measurable priceArg := measurable_snd.snd
variable (s : Scan (zone T) (field T A B))

include s in
lemma baseVersion : Version T (fun n a => base (atAge n T A B a)) :=
  toVersion (s.baseW measurable_price).val_meas
    (fun z h => ((s.baseW measurable_price).val_eq z h).symm)

include s in
lemma firstVersion (i : ℤ) : Version T (fun n a b => first (atAge n T A B a) b i) :=
  toVersion ((s.up i).baseW measurable_price).val_meas
    (fun z h => (((s.up i).baseW measurable_price).val_eq z h).symm)

include s in
lemma lastVersion (i : ℤ) : Version T (fun n a b => last (atAge n T A B a) b i) :=
  toVersion (s.lastW measurable_price i).val_meas
    (fun z h => ((s.lastW measurable_price i).val_eq z h).symm)

include s in
lemma gainVersion (i : ℤ) : Version T (fun n a b => gain (atAge n T A B a) i b) := by
  let w := fun j => (s.b j).addW (realW measurable_price)
  obtain ⟨S,hS,eS⟩ := ((w i).ltRel (s.a i)).and ((s.a (i+1)).ltRel (w (i+1)))
  let u := (s.a i).valR
  let d := fun z => (s.b (i+1)).valR z + priceArg z
  let l := fun z => missingLeft i (u z) (d z)
  let r := fun z => missingRight i (u z) (d z)
  let R := fun j => ((s.up j).baseW measurable_price).valR
  let H := fun j => (s.h j).valR
  let g := fun (j : ℤ) (m : Trial → Missing) (z : Trial) =>
    max ((m z).score + H (m z).site z - R j z) 0
  have hu : Measurable u := (s.a i).val_meas
  have hd : Measurable d := (s.b (i+1)).val_meas.add measurable_price
  have hg (j : ℤ) (m : Trial → Missing) (hs : Measurable fun z => (m z).score)
      (hh : Measurable fun z => H (m z).site z) : Measurable (g j m) :=
    ((hs.add hh).sub ((s.up j).baseW measurable_price).val_meas).max measurable_const
  have hl : Measurable (g i l) := by
    apply hg i l ((hu.add measurable_const).min hd)
    simp only [l,missingLeft,apply_ite H,ite_apply]
    exact Measurable.ite (measurableSet_lt hd (hu.add (measurable_const (a := 1))))
      (s.h (i+1)).val_meas (s.h i).val_meas
  have hr : Measurable (g (i+1) r) := by
    apply hg (i+1) r (hu.min (hd.add measurable_const))
    simp only [r,missingRight,apply_ite H,ite_apply]
    exact Measurable.ite (measurableSet_lt hu (hd.add (measurable_const (a := 1))))
      (s.h (i-1)).val_meas (s.h i).val_meas
  refine toVersion ((hl.add hr).indicator hS) ?_
  intro z hz
  change _ = gain (field T A B z) i (priceArg z)
  have he : boundary (field T A B z) (priceArg z) i ↔ z ∈ S := eS z hz
  by_cases h : z ∈ S
  · rw [indicator_of_mem h,gain,ite_eq_left (he.mpr h)]
    have ex (j : ℤ) (m : Trial → Missing) :
        g j m z = excess (field T A B z) (priceArg z) j (m z) := by
      unfold g excess H R
      rw [← (s.h _).val_eq z hz,← ((s.up j).baseW measurable_price).val_eq z hz]
      rfl
    rw [Pi.add_apply,ex,ex]
    simp only [l,r,u,d,(s.a i).val_eq z hz,(s.b (i+1)).val_eq z hz]
  rw [indicator_of_notMem h,gain,ite_eq_right (mt he.mp h)]

include s in
lemma xVersion (i : ℤ) : Version T (fun n a _ => X n T A B (a,i)) := by
  obtain ⟨f,hf,ef⟩ := gainVersion s i
  let k := fun z : Trial × ℝ => f (z.1.1,z.1.2.1,z.2)
  have hk : Measurable k := hf.comp
    (measurable_fst.fst.prodMk (measurable_fst.snd.fst.prodMk measurable_snd))
  have hm : StronglyMeasurable (fun z : Trial => ∫ b : ℝ, k (z,b)) :=
    hk.stronglyMeasurable.integral_prod_right'
  refine toVersion hm.measurable ?_
  rintro ⟨n,a,b⟩ ⟨hn,ha⟩
  exact integral_congr_ae (Filter.Eventually.of_forall fun x => ef n hn a ha x)

end Observe

end TetrominoDeposition.Sh.Vacancy
