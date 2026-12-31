/-
Le Chen. Factorization of the full joint law of the gaps. Book, Chapter 7.
-/
module

public import TetrominoDeposition.Ring.Strip
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Ring

open Graphical

variable {E : Type} [MeasurableSpace E] [MeasurableSingletonClass E]
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ν : Measure E} [IsProbabilityMeasure ν] {Z : Ω → ℕ → E} {c : E}

lemma gap_mass [Countable E] (h : IID P ν Z) (hc : 0 < ν.real {c})
    (n : ℕ) (v : Fin n → ℕ) :
    P.real {ω | ∀ i : Fin n, gaps c (Z ω) i.val = v i} =
      ∏ i, (1-ν.real {c})^(v i) * ν.real {c} := by
  induction n generalizing Z with
  | zero => simp
  | succ n ih =>
    let D := {z : ℕ → E | ∀ i : Fin n, gaps c z i.val = v i.succ}
    have md : MeasurableSet D := by
      simp only [D,ofPred_forall]
      exact MeasurableSet.iInter fun i =>
        (show Measurable (fun z => gaps c z i.val) from (gaps_meas c).eval)
          (measurableSet_singleton _)
    have he : {ω | ∀ i : Fin (n+1), gaps c (Z ω) i.val = v i} =
        {ω | failures c (Z ω) = v 0 ∧ afterHit c (Z ω) ∈ D} := by
      ext ω
      simp only [mem_ofPred_eq,Fin.forall_fin_succ]
      rfl
    rw [he,first_tail h hc _ _ md,Fin.prod_univ_succ]
    exact congrArg (_ * ·) (ih (h.later (v 0+1)) (fun i => v i.succ))

lemma gap_law [Countable E] (h : IID P ν Z) (hc : 0 < ν.real {c})
    {p : unitInterval} (hp : (p : ℝ) = ν.real {c}) (n : ℕ) :
    HasLaw (fun ω (i : Fin n) => gaps c (Z ω) i.val)
      (Measure.pi fun _ : Fin n => geometricMeasure p) P := by
  let G := fun ω (i : Fin n) => gaps c (Z ω) i.val
  have mg : Measurable G := Measurable.of_eval fun i => ((gaps_meas c).comp h.1).eval
  have hp0 : p ≠ 0 := fun he => by rw [he] at hp; exact hc.ne hp
  refine ⟨mg.aemeasurable,Measure.ext_of_singleton fun v => ?_⟩
  rw [Measure.map_apply mg (measurableSet_singleton v)]
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
  have he : G ⁻¹' {v} = {ω | ∀ i : Fin n, gaps c (Z ω) i.val = v i} := by
    ext ω
    exact funext_iff
  rw [he,← measureReal_def,gap_mass h hc,Measure.pi_singleton,ENNReal.toReal_prod]
  exact Finset.prod_congr rfl fun i _ => by
    rw [← measureReal_def,geometricMeasure_real_singleton hp0,hp]

omit [MeasurableSingletonClass E] in
lemma iid_of_prefix (m : Measurable Z)
    (hl : ∀ n, HasLaw (fun ω (i : Fin n) => Z ω i.val) (Measure.pi fun _ : Fin n => ν) P) :
    IID P ν Z := by
  have marginal (k : ℕ) : HasLaw (fun ω => Z ω k) ν P :=
    (measurePreserving_eval (fun _ : Fin (k+1) => ν) (Fin.last k)).hasLaw.comp (hl _)
  refine ⟨m,iIndepFun_iff_finset.mpr fun s => ?_,marginal⟩
  let n := s.sup id + 1
  let e : s → Fin n := fun i => ⟨i.val,Nat.lt_succ_of_le (Finset.le_sup (f:=id) i.property)⟩
  have he : Injective e := fun i j eq => Subtype.ext (congrArg Fin.val eq)
  have hi := (iIndepFun_iff_hasLaw_pi_pi (fun i : Fin n => marginal i.val)).mpr (hl n)
  exact hi.precomp (g := e) he

lemma gaps_iid [Countable E] (h : IID P ν Z) (hc : 0 < ν.real {c})
    {p : unitInterval} (hp : (p : ℝ) = ν.real {c}) :
    IID P ((geometricMeasure p).map Nat.succ) (fun ω i => gaps c (Z ω) i + 1) := by
  have m := (gaps_meas c).comp h.1
  have hi := iid_of_prefix m (gap_law h hc hp)
  have ms : Measurable Nat.succ := measurable_of_countable _
  have hl : HasLaw Nat.succ ((geometricMeasure p).map Nat.succ) (geometricMeasure p) :=
    ⟨ms.aemeasurable,rfl⟩
  exact ⟨Measurable.of_eval fun _ => ms.comp m.eval,hi.2.1.comp (fun _ => Nat.succ)
    (fun _ => ms),fun i => hl.comp (hi.2.2 i)⟩

end TetrominoDeposition.Ring
