/- Le Chen. Square X4b. The cap, the floor and the price window, Chapter 20. Use the countable
X1b scans also for the two unpriced, unshifted maxima. -/
module

public import TetrominoDeposition.Sh.VacancyTruncationTarget
public import TetrominoDeposition.Sh.VacancyLaws.Joint
public import TetrominoDeposition.Sh.Vacancy.Closure

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false
open Set MeasureTheory
open scoped Classical

namespace TetrominoDeposition.Sh.Vacancy.Observe

open Graphical Anchor Exchange.PriceIdentity

variable {T : Time} {A B : Sources}

/-- This maximum has no price or shift. The finite set may depend on the input. -/
lemma ordinaryVersion (C : Sources)
    (u : ∀ i, RWbMeas (zone T) (fun z => arrival z.1 C (pre T)
      (face T z.2.1.toNNReal) i))
    (h : ∀ i, RWbMeas (zone T) (fun z => continuation z.1
      (face T z.2.1.toNNReal) (post 0) i))
    (fin : ∀ z ∈ zone T, (live (arrival z.1 C (pre T) (face T z.2.1.toNNReal))).Finite) :
    Version T (fun n _ _ => maximum n T C) := by
  let m := gSupRW (F := fun z : Trial => arrival z.1 C (pre T) (face T z.2.1.toNNReal))
    (H := fun z : Trial => continuation z.1 (face T z.2.1.toNNReal) (post 0))
    u h fun z hz => ⟨(fin z hz).toFinset,fun _ hi => (fin z hz).mem_toFinset.mpr hi⟩
  refine toVersion m.val_meas ?_
  intro z hz
  rw [← m.val_eq z hz]
  change (sSup (range fun i => arrival z.1 C (pre T) (face T z.2.1.toNNReal) i +
    continuation z.1 (face T z.2.1.toNNReal) (post 0) i)).unbotD 0 = _
  rw [(best_total hz.1 C (face_span T z.2.1).1 (face_span T z.2.1).2).csSup_eq]
  rfl

variable (s : Scan (zone T) (field T A B))

include s in
/-- The boundary uses both vacancy flags. Values with a missing arrival
are never compared by treating that arrival as a real zero. -/
lemma densityVersion (i : ℤ) (L : ℝ) :
    Version T (fun n a => density n T A B (a,i) L) := by
  obtain ⟨a,ha,ea⟩ := ordinaryVersion (T := T) A s.a s.h s.fa
  obtain ⟨d,hd,ed⟩ := ordinaryVersion (T := T) B s.b s.h s.fb
  let w := fun j => (s.b j).addW (realW measurable_price)
  obtain ⟨S,hS,eS⟩ := ((w i).ltRel (s.a i)).and ((s.a (i+1)).ltRel (w (i+1)))
  let E := {z | |priceArg z - (a z - d z)| ≤ L} ∩ S
  have hE : MeasurableSet E :=
    (measurableSet_le (continuous_abs.measurable.comp (measurable_price.sub (ha.sub hd))) measurable_const).inter hS
  let floor := fun z => max (a z) (d z + priceArg z) - L
  have hf : Measurable floor := (ha.max (hd.add measurable_price)).sub measurable_const
  let u := (s.a i).valR
  let v := fun z => (s.b (i+1)).valR z + priceArg z
  let l := fun z => missingLeft i (u z) (v z)
  let r := fun z => missingRight i (u z) (v z)
  let R := fun j => ((s.up j).baseW measurable_price).valR
  let H := fun j => (s.h j).valR
  let g := fun (j : ℤ) (m : Trial → Missing) (z : Trial) =>
    min L (max ((m z).score + H (m z).site z - max (R j z) (floor z)) 0)
  have hu : Measurable u := (s.a i).val_meas
  have hv : Measurable v := (s.b (i+1)).val_meas.add measurable_price
  have hg (j : ℤ) (m : Trial → Missing) (hs : Measurable fun z => (m z).score)
      (hh : Measurable fun z => H (m z).site z) : Measurable (g j m) :=
    measurable_const.min (((hs.add hh).sub
      (((s.up j).baseW measurable_price).val_meas.max hf)).max measurable_const)
  have hl : Measurable (g i l) := by
    apply hg i l ((hu.add measurable_const).min hv)
    simp only [l,missingLeft,apply_ite H,ite_apply]
    exact Measurable.ite (measurableSet_lt hv (hu.add (measurable_const (a := 1))))
      (s.h (i+1)).val_meas (s.h i).val_meas
  have hr : Measurable (g (i+1) r) := by
    apply hg (i+1) r (hu.min (hv.add measurable_const))
    simp only [r,missingRight,apply_ite H,ite_apply]
    exact Measurable.ite (measurableSet_lt hu (hv.add (measurable_const (a := 1))))
      (s.h (i-1)).val_meas (s.h i).val_meas
  refine toVersion ((hl.add hr).indicator hE) ?_
  intro z hz
  have e₁ : a z = maximum z.1 T A := ea z.1 hz.1 z.2.1 hz.2 z.2.2
  have e₂ : d z = maximum z.1 T B := ed z.1 hz.1 z.2.1 hz.2 z.2.2
  have he : (|priceArg z - (maximum z.1 T A - maximum z.1 T B)| ≤ L ∧
      boundary (field T A B z) (priceArg z) i) ↔ z ∈ E := by
    rw [← e₁,← e₂]
    exact and_congr Iff.rfl (eS z hz)
  change _ = cappedGain (field T A B z) (maximum z.1 T A) (maximum z.1 T B) L i (priceArg z)
  by_cases h : z ∈ E
  · rw [indicator_of_mem h,cappedGain,ite_eq_left (he.mpr h)]
    have ex (j : ℤ) (m : Trial → Missing) :
        g j m z = cappedTerm (field T A B z) L (floor z) (priceArg z) j (m z) := by
      unfold g cappedTerm height H R
      rw [← (s.h _).val_eq z hz,← ((s.up j).baseW measurable_price).val_eq z hz]
      rfl
    rw [Pi.add_apply,ex,ex]
    simp only [l,r,u,v,floor,e₁,e₂,(s.a i).val_eq z hz,(s.b (i+1)).val_eq z hz]
  rw [indicator_of_notMem h,cappedGain,ite_eq_right (mt he.mp h)]

include s in
lemma cappedVersion (i : ℤ) (L : ℝ) :
    Version T (fun n a _ => capped n T A B (a,i) L) := by
  obtain ⟨f,hf,ef⟩ := densityVersion s i L
  let k := fun z : Trial × ℝ => f (z.1.1,z.1.2.1,z.2)
  have hk : Measurable k := hf.comp
    (measurable_fst.fst.prodMk (measurable_fst.snd.fst.prodMk measurable_snd))
  have hm : StronglyMeasurable (fun z : Trial => ∫ b : ℝ, k (z,b)) :=
    hk.stronglyMeasurable.integral_prod_right'
  refine toVersion hm.measurable ?_
  rintro ⟨n,a,b⟩ ⟨hn,ha⟩
  exact integral_congr_ae (Filter.Eventually.of_forall fun x => ef n hn a ha x)

end TetrominoDeposition.Sh.Vacancy.Observe
