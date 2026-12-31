/-
Le Chen. T:sh-order, I4a, following SQ1 Q4e. Uniform second moment of a bond discrepancy.
Book, Chapter 20. Adapted from Sh/Scales/PairSquare.lean for the upright bar (move reward
3/4).
-/
module

public import TetrominoDeposition.Sh.UprightScales.PairBonds

public import TetrominoDeposition.Ages.TailMomentPower

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Function Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Sh.UprightScales.Compare

open Graphical
open Cell (initialWindow)

universe u

open TetrominoDeposition.Sh.UprightScales.Path Ages.Diagram

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {T t r s : Time} {v B w C c z σ D h a b : ℝ}
open Speed Ages

variable {g : ℝ → ℝ} {L A f : Time → ℝ} {ν : Measure (Profile ℝ)} {cap : ℝ}

lemma square_zero (I : Inputs.{u}) (V : Model.{u} g L ν) :
    ∃ R : ℝ, 0 < R ∧ ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω)
      [IsProbabilityMeasure P] (N : Ω → Counts), Clocks P N → ∀ t : Time,
      Integrable (fun z => delta N t 0 z ^ 2) (ν.prod P) ∧
      (∫ z, delta N t 0 z ^ 2 ∂ν.prod P) ≤ R := by
  obtain ⟨a,_,C,c,_,ha,_,_,hc,hg,_⟩ := I.2.2.2.2
  have := V.attains.1
  let M := ∫ p, grad p 0 ^ 2 ∂ν
  let R := 2*(M + tailFactor c C 2)
  refine ⟨|R|+1,by positivity,?_⟩
  intro Ω _ P _ N H t
  let X := Upright.Equilibrium.bond N t 0 0
  let F := fun z : Profile ℝ × Ω => X z.2
  let W := fun z : Profile ℝ × Ω => grad (run (3/4) (N z.2) full 0 z.1 t) 0
  have hX : Integrable X P := (I.2.2.1.2.2 Ω P N H t 0).1
  have ht (z : ℝ) (hz : 1 ≤ z) : P.real {ω | z < |X ω|} ≤ C * Real.exp (-c*z) := by
    rw [neg_mul]
    exact (hg Ω P N H).2 t 0 0 z (by simpa using ha.le) hz
  have hp := tail_power hX.abs.aemeasurable (Eventually.of_forall fun _ => abs_nonneg _)
    hc one_pos (C := C) (by simpa only [mul_one] using ht) 2
  simp only [sq_abs,one_pow,mul_one] at hp
  have hF : Integrable (fun z => F z ^ 2) (ν.prod P) := hp.1.comp_snd ν
  have hF' : (∫ z, F z ^ 2 ∂ν.prod P) ≤ tailFactor c C 2 := by
    unfold F
    rw [integral_fun_snd (fun ω => X ω ^ 2),probReal_univ,one_smul]
    exact hp.2
  have hδ : MemLp (fun z => F z - W z) 2 (ν.prod P) :=
    (V.past Ω P N H 2 (by norm_num) (by norm_num) 0).1 t
  have hfl : MemLp F 2 (ν.prod P) :=
    (memLp_two_iff_integrable_sq (hX.comp_snd ν).aestronglyMeasurable).mpr hF
  have hW : Integrable (fun z => W z ^ 2) (ν.prod P) := by
    have he : MemLp W 2 (ν.prod P) := by
      convert hfl.sub hδ using 1
      ext z
      simp
    exact he.integrable_sq
  have hW' : (∫ z, W z ^ 2 ∂ν.prod P) = M := by
    have hm : Measurable (fun p : Profile ℝ => grad p 0 ^ 2) := by unfold grad; fun_prop
    have he := (V.attains.2.2.2.2.2 Ω P N H t).integral_comp hm.aestronglyMeasurable
    simpa only [comp_def,W,grad,repin,sub_self,sub_zero,zero_add,M] using he
  have he : (fun z => delta N t 0 z ^ 2) =ᵐ[ν.prod P] fun z => (F z - W z)^2 := by
    filter_upwards [delta_eq (ν := ν) I.1 H t] with z he
    rw [he,sq_abs]
    exact (sub_sq_comm _ _)
  refine ⟨hδ.integrable_sq.congr he.symm,?_⟩
  rw [integral_congr_ae he]
  have hi : Integrable (fun z => 2*(F z ^ 2 + W z ^ 2)) (ν.prod P) := (hF.add hW).const_mul _
  refine (integral_mono hδ.integrable_sq hi (fun z => by nlinarith [sq_nonneg (F z + W z)])).trans ?_
  rw [integral_const_mul,integral_add hF hW,hW']
  exact le_trans (by unfold R; linarith only [hF']) ((le_abs_self R).trans
    (le_add_of_nonneg_right zero_le_one))

end TetrominoDeposition.Sh.UprightScales.Compare
