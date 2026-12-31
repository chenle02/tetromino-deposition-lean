/-
Le Chen. From anchor cylinders to the whole launch sequence. Book, Chapters 1 and 17.
-/
module

public import TetrominoDeposition.Ring.ModelTarget
public import Mathlib.Probability.Independence.Process.Basic

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter

namespace TetrominoDeposition.Ring

open Graphical

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {L : ℕ} [NeZero L] {K : Ω → Time → ℕ} {X : Ω → ℕ → ZMod L}

/-- An arbitrary event of the total clock can be retained in each
finite test. Its mass need not be positive. -/
theorem anchors_of_cylinders (mK : Measurable K) (mX : Measurable X)
    (h : ∀ (s : Finset ℕ) (v : ℕ → ZMod L) (D : Set (Time → ℕ)), MeasurableSet D →
      P {ω | K ω ∈ D ∧ ∀ k ∈ s, X ω k = v k} =
        P (K ⁻¹' D) * ∏ k ∈ s, (uniformOn (univ : Set (ZMod L))) {v k}) :
    IID P (uniformOn univ) X ∧ IndepFun K X P := by
  let ν := uniformOn (univ : Set (ZMod L))
  have : IsProbabilityMeasure ν := by unfold ν; infer_instance
  let R (s : Finset ℕ) (ω : Ω) (i : s) := X ω i.val
  have mR (s : Finset ℕ) : Measurable (R s) := Measurable.of_eval fun _ => mX.eval
  have restricted (s : Finset ℕ) (D : Set (Time → ℕ)) (hD : MeasurableSet D) :
      (P.restrict (K ⁻¹' D)).map (R s) =
        P (K ⁻¹' D) • Measure.pi (fun _ : s => ν) := by
    refine Measure.ext_of_singleton fun y => ?_
    let v (k : ℕ) := if hk : k ∈ s then y ⟨k,hk⟩ else 0
    have ev (i : s) : v i.val = y i := by simp [v,i.property]
    have eq : K ⁻¹' D ∩ R s ⁻¹' {y} = {ω | K ω ∈ D ∧ ∀ k ∈ s, X ω k = v k} := by
      ext ω
      change (K ω ∈ D ∧ R s ω = y) ↔ K ω ∈ D ∧ ∀ k ∈ s, X ω k = v k
      constructor
      · rintro ⟨hd,he⟩
        exact ⟨hd, fun k hk => (congrFun he ⟨k,hk⟩).trans (ev ⟨k,hk⟩).symm⟩
      · rintro ⟨hd,he⟩
        exact ⟨hd, funext fun i => (he i.val i.property).trans (ev i)⟩
    rw [Measure.map_apply (mR s) (measurableSet_singleton y),
      Measure.restrict_apply (mR s (measurableSet_singleton y)), inter_comm, eq,
      h s v D hD, smul_apply, smul_eq_mul, Measure.pi_singleton,
      ← s.prod_coe_sort (fun k => ν {v k})]
    simp only [ev,ν]
  have law (s : Finset ℕ) : HasLaw (R s) (Measure.pi fun _ : s => ν) P := by
    refine ⟨(mR s).aemeasurable, ?_⟩
    simpa only [preimage_univ,Measure.restrict_univ,measure_univ,one_smul] using
      restricted s univ MeasurableSet.univ
  have marginal (k : ℕ) : HasLaw (fun ω => X ω k) ν P := by
    let s : Finset ℕ := {k}
    let i : s := ⟨k,Finset.mem_singleton_self k⟩
    exact (measurePreserving_eval (fun _ : s => ν) i).hasLaw.comp (law s)
  refine ⟨⟨mX,iIndepFun_iff_finset.mpr ?_,marginal⟩,?_⟩
  · intro s
    exact (iIndepFun_iff_hasLaw_pi_pi (fun i : s => marginal i.val)).mpr (law s)
  · refine IndepFun.indepFun_process (Y := fun k ω => X ω k) mK (fun _ => mX.eval) ?_
    intro s
    change IndepFun K (R s) P
    refine indepFun_iff_measure_inter_preimage_eq_mul.mpr ?_
    intro D E hD hE
    rw [inter_comm, ← Measure.restrict_apply (mR s hE), ← Measure.map_apply (mR s) hE,
      restricted s D hD, smul_apply, smul_eq_mul, ← (law s).map_eq, Measure.map_apply (mR s) hE]

end TetrominoDeposition.Ring
