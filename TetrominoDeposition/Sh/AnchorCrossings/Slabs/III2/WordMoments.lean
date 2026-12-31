/- Le Chen. III.2, Chapter 20. The fixed-duration drift and two exponential moments from the
single V2 bound. -/
module

public import TetrominoDeposition.Sh.AnchorCrossings.Slabs.III2.Rule

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Sh.Crossing.Slab.III2.Panel

open Graphical (Counts Time good regular ring Clocks)
open Shells Shells.Variables
open Cell (AxisZ)

universe u

open Graphical Cell Ring.Join Real

variable {f : AnchorPathRule} {v c C t₁ : ℝ} {B : ℝ → ℝ}

lemma step_moments {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N : Ω → Counts} (hn : Clocks P N) (h : AnchorChosenPaths.{u} f v B C c t₁)
    {l : Time} (hl : t₁ ≤ (l:ℝ)) (hB : 0 < B l) (hc : 0 ≤ c) (k : ℕ) (d : Bool) :
    let F := fun q : Ω × (ℕ → ℝ) => readStep f l d ((N q.1,marks full),q.2 k)
    let Z := fun q => ((F q).1:ℝ)
    let Q := fun q => ((F q).2:ℝ)
    (Integrable Z (P.prod coins) ∧
      c * B l ^ 2 ≤ (if d then (1:ℝ) else -1) * ∫ q, Z q ∂(P.prod coins) ∧
      Integrable (fun q => exp (c * (|Z q| / B l ^ 2))) (P.prod coins) ∧
      ∫ q, exp (c * (|Z q| / B l ^ 2)) ∂(P.prod coins) ≤ C) ∧
    (Integrable (fun q => exp (c / B l * max 0 ((l : ℝ) * v - Q q))) (P.prod coins) ∧
      ∫ q, exp (c / B l * max 0 ((l : ℝ) * v - Q q)) ∂(P.prod coins) ≤ C) := by
  intro F Z Q
  let word := fun p : Ω × Bool => f l d (anchorSlab (N p.1) 0 l 0,p.2)
  let μ := P.prod (bernoulliMeasure true false unitInterval.half)
  let z := fun p => ((word p).sum : ℝ)
  let e := fun p => exp (c * (|z p| / B l ^ 2 +
      max ((l : ℝ)*v - reward 1 (word p)) 0 / B l))
  have hp := (pick_law P k).hasLaw
  obtain ⟨_,hZ,hpl,hmi,hE⟩ := (h l hl).2 Ω P N hn 0 0
  have hzi : Integrable z μ := hZ d
  have hz : Integrable Z (P.prod coins) := hp.integrable_comp hzi
  have hint : (∫ q, Z q ∂(P.prod coins)) = ∫ p, z p ∂μ :=
    hp.integral_comp hzi.aestronglyMeasurable
  have hmean : c * B l ^ 2 ≤ (if d then (1:ℝ) else -1) * ∫ p, z p ∂μ := by
    cases d
    · simp only [Bool.false_eq_true,↓reduceIte,neg_one_mul]
      exact le_neg.mpr hmi
    · simp only [↓reduceIte,one_mul]
      exact hpl
  have hm : Measurable F :=
    (readStep_meas (h l hl).1 d).comp (((hn.1.comp measurable_fst).prodMk
      measurable_const).prodMk ((measurable_pi_apply k).comp measurable_snd))
  have hq : Measurable Q := (measurable_of_countable fun o : ℤ × ℤ => (o.2 : ℝ)).comp hm
  have hE' : Integrable e μ ∧ (∫ p, e p ∂μ) ≤ C := hE d
  have he : (fun q => exp (c * (|Z q| / B l ^ 2 +
      max 0 ((l:ℝ)*v - Q q) / B l))) = e ∘ pick k := by
    funext q
    have eq : Q q = reward 1 (word (pick k q)) := by
      change (((word (pick k q)).length : ℤ) : ℝ) = _
      simp [reward]
    rw [eq,max_comm]
    rfl
  have hmom := dir_moments (P := P.prod coins) (W := B l ^ 2) (Bt := B l) (C := C)
    (L := (l:ℝ)*v) (pow_pos hB 2) hB hc hz.aestronglyMeasurable hq.aestronglyMeasurable
    (by rw [he]; exact hp.integrable_comp hE'.1)
    (by rw [he]; exact (hp.integral_comp hE'.1.aestronglyMeasurable).trans_le hE'.2)
  exact ⟨⟨hz,by rwa [hint],hmom.1⟩,hmom.2⟩

end TetrominoDeposition.Sh.Crossing.Slab.III2.Panel
