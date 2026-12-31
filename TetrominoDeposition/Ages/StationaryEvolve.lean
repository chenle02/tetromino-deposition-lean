/-
Le Chen. Evolving an arbitrary real profile on the fresh sticky slab. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.ClockInput
public import TetrominoDeposition.Ages.SlabScore
public import TetrominoDeposition.Cell.Tilt
public import TetrominoDeposition.Cell.OneCellLaw
import Mathlib.Topology.Order.Lattice
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open MeasureTheory

namespace TetrominoDeposition.Ages.Diagram

open Graphical Cell

universe v

variable {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω} {ω : Ω}

lemma evolve_output (_h : LineInput.{v}) (hn : good (X.N ω)) (_hd : exactDepth (X.N ω))
    (t : ℝ) (P : Profile ℝ) (y : ℤ) :
    (∀ i q, X.HasScore 0 t 0 i y ω q → P i + q ≤ X.evolve t P ω y) ∧
      ∃ i q, X.HasScore 0 t 0 i y ω q ∧ X.evolve t P ω y = P i + q := by
  have hs : X.slab 0 t = initialWindow (X.physical t) := by
    simp [slab,moveWindow,physical,initialWindow]
  have ht : (0 : Time) ≤ X.physical t := bot_le
  have he (i k : ℤ) : P i + (X.d * k - X.drift * t) =
      X.d * (P i / X.d + k) - X.drift * t := by
    rw [mul_add,mul_div_cancel₀ _ X.d_pos.ne']
    ring
  constructor
  · rintro i q ⟨k,hk,rfl⟩
    rw [hs] at hk
    rw [zero_mul,add_zero,he]
    exact sub_le_sub (mul_le_mul_of_nonneg_left
      (Cell.score_le hn ht (fun i => P i / X.d) hk) X.d_pos.le) le_rfl
  obtain ⟨i,k,hk,hw⟩ := Cell.winner hn ht (marks (X.B ω)) (fun i => P i / X.d) y
  refine ⟨i,X.d*k-X.drift*t,⟨k,?_,by rw [zero_mul,add_zero]⟩,?_⟩
  · rw [hs]
    exact hk
  rw [he,evolve,hw]

/-- For fixed clocks only finitely many routes enter the maximum. -/
lemma evolve_continuous (_h : LineInput.{v}) (hn : good (X.N ω)) (_hd : exactDepth (X.N ω))
    (t : ℝ) (y : ℤ) : Continuous (fun P => X.evolve t P ω y) := by
  let b := marks (X.B ω)
  let H (P : Profile ℝ) (i : ℤ) := P i / X.d
  let f (p : List ℤ × ℤ × ℤ) (P : Profile ℝ) := offer (H P) p
  have hf := (path_formula hn b 0 (X.physical t) bot_le y).1
  have hm (P : Profile ℝ) := profile_max (b := b) (s := 0) (t := X.physical t) (y := y) hn (H P)
  obtain ⟨p,hp,_⟩ := (hm 0).1
  have ht : hf.toFinset.Nonempty := ⟨p,hf.mem_toFinset.mpr hp⟩
  have he : (fun P => flow realStep (X.N ω) b 0 (H P) (X.physical t) y) =
      (fun P => hf.toFinset.sup' ht (fun p => f p P)) := by
    funext P
    obtain ⟨⟨q,hq,he⟩,hu⟩ := hm P
    apply le_antisymm
    · exact he.ge.trans (Finset.le_sup' (fun p => f p P) (hf.mem_toFinset.mpr hq))
    exact Finset.sup'_le ht (fun p => f p P) fun q hq => hu ⟨q,hf.mem_toFinset.mp hq,rfl⟩
  have hc : Continuous (fun P => flow realStep (X.N ω) b 0 (H P) (X.physical t) y) := by
    rw [he]
    refine Continuous.finset_sup'_apply (f := f) ht fun p _ => ?_
    change Continuous (fun P : Profile ℝ => P p.2.1 / X.d + (p.2.2 : ℝ))
    have hi : Continuous (fun P : Profile ℝ => P p.2.1) := continuous_apply p.2.1
    exact (hi.div_const X.d).add continuous_const
  exact (continuous_const.mul hc).sub continuous_const

lemma evolve_joint (X : Diagram Ω) (t : ℝ) (y : ℤ) :
    Measurable (fun z : Profile ℝ × Ω => X.evolve t z.1 z.2 y) := by
  obtain ⟨R,hR,he⟩ := real_flow_causal 0 (X.physical t) y
  have hi := cell_inputs X.clocks
  have hs := (measurable_stopped (X.physical t)).comp (hi.1.1.prodMk hi.2.1)
  have hp : Measurable (fun P : Profile ℝ => fun i => P i / X.d) :=
    Measurable.of_eval fun i => (measurable_pi_apply i).div_const _
  simp_rw [evolve,he]
  exact (measurable_const.mul
    (hR.comp ((hs.comp measurable_snd).prodMk (hp.comp measurable_fst)))).sub measurable_const

lemma evolve_measurable (_h : LineInput.{v}) (_hk : X.KernelInput) {t : ℝ} (_ht : 0 ≤ t)
    (y : ℤ) (ν : Measure (Profile ℝ)) [IsProbabilityMeasure ν] :
    AEMeasurable (fun z : Profile ℝ × Ω => X.evolve t z.1 z.2 y) (ν.prod X.law) :=
  (X.evolve_joint t y).aemeasurable

end TetrominoDeposition.Ages.Diagram
