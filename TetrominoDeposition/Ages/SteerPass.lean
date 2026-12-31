/-
Le Chen. Success and failure for prescribed sites on a sticky slab. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.SlabLaw
public import TetrominoDeposition.Ages.ScoreReflect

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Ages

open Graphical

namespace Diagram

universe v

variable {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω}

open Cell

def success (X : Diagram Ω) (a p u B : ℝ) (x y : ℤ) : Set Ω :=
  {ω | ∃ q, X.HasScore a p u x y ω q ∧ p*X.speed u-B ≤ q}

def failure (X : Diagram Ω) (a p u B : ℝ) (x y : ℤ) := (X.success a p u B x y)ᶜ

variable {a p u B : ℝ}

lemma success_reads (h : LineInput.{v}) (hk : X.KernelInput) (ha : 0 ≤ a) (hp : 0 ≤ p)
    (u B : ℝ) (x y : ℤ) : X.Reads (X.past (a+p)) (X.success a p u B x y) :=
  (X.past_sees h ha hp le_rfl).test hk ha hp u x y _

lemma failure_prob (h : LineInput.{v}) (hk : X.KernelInput) (ha : 0 ≤ a) (hp : 0 ≤ p)
    (u B : ℝ) (x y : ℤ) : X.law.real (X.failure a p u B x y) =
      1-X.law.real (X.success a p u B x y) :=
  probReal_compl_eq_one_sub₀ ((success_reads h hk ha hp u B x y).nullSet (X.clock_cut h _).1)

lemma failure_law (h : LineInput.{v}) (hk : X.KernelInput) (ha : 0 ≤ a) (hp : 0 ≤ p)
    (u B : ℝ) (x y : ℤ) :
    X.law.real (X.failure a p u B x y) = X.law.real (X.failure 0 p u B (x-y) 0) := by
  rw [failure_prob h hk ha hp,failure_prob h hk le_rfl hp]
  congr 1
  simpa only [success,sub_add_cancel] using slab_test_law hk ha hp u (x-y) y (fun q => p*X.speed u-B ≤ q)

lemma success_reflect (X : Diagram Ω) (h : LineInput.{v}) (p B : ℝ) (x : ℤ) :
    X.law.real (X.success 0 p 0 B (-x) 0) = X.law.real (X.success 0 p 0 B x 0) := by
  let w := X.slab 0 p
  let E := {z : Counts × Marks | ∃ k : ℤ, (x,k) ∈ tested z 0 w .output ∧
    p*X.speed 0-B ≤ X.d*k-X.drift*p}
  have hm : MeasurableSet E := by
    simp only [E,ofPred_exists,ofPred_and]
    exact MeasurableSet.iUnion fun k =>
      (tested_meas 0 w .output (x,k)).inter (MeasurableSet.const _)
  have hr := (spatial_record_law X.clocks).comp
    (measurable_fst.prodMk (marks_meas.comp measurable_snd))
  let Y := fun ω => (X.N ω,marks (X.B ω))
  let Z := fun ω => (reflectCounts (X.N ω),marks (reflectBits (X.B ω)))
  have he : X.success 0 p 0 B x 0 =ᵐ[X.law] Y ⁻¹' E := by
    filter_upwards [search_event X.clocks.1] with ω hω
    simp only [Y,E,mem_preimage,mem_ofPred_eq,tested_eq hω.1,choices,EndFixed.start,
      EndFixed.finish,zero_add,success,HasScore,zero_mul,add_zero,w]
    constructor
    · rintro ⟨_,⟨k,hk,rfl⟩,h'⟩
      exact ⟨k,hk,h'⟩
    rintro ⟨k,hk,h'⟩
    exact ⟨_,⟨k,hk,rfl⟩,h'⟩
  have he' : X.success 0 p 0 B (-x) 0 =ᵐ[X.law] Z ⁻¹' E := by
    filter_upwards [search_event (reflect_inputs X.clocks).1] with ω hω
    have hn : good (reflectCounts (X.N ω)) := hω.1
    have hh := (h.2.2.1.2.1 (X.N ω) (X.B ω) w).1
    simp only [Z,E,mem_preimage,mem_ofPred_eq,tested_eq hn,choices,EndFixed.start,
      EndFixed.finish,zero_add,hh,neg_zero,success,HasScore,zero_mul,add_zero]
    constructor
    · rintro ⟨_,⟨k,hk,rfl⟩,h'⟩
      exact ⟨k,hk,h'⟩
    rintro ⟨k,hk,h'⟩
    exact ⟨_,⟨k,hk,rfl⟩,h'⟩
  unfold Measure.real
  rw [measure_congr he,measure_congr he']
  exact congrArg ENNReal.toReal (hr.measure_mem_eq hm)

end Diagram

end TetrominoDeposition.Ages
