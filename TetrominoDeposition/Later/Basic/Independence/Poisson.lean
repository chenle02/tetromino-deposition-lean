/- Le Chen. T:independence. Dependence at every strictly positive clock time. -/
module

public import TetrominoDeposition.Later.Basic.Independence.Series
public import TetrominoDeposition.Later.Basic.Independence.Fixed
public import TetrominoDeposition.Cell.MovingMark
public import TetrominoDeposition.Ring.Observe

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal
namespace TetrominoDeposition.Later.Basic.Columns

open Graphical _root_.TetrominoDeposition.Ring

variable {L : ℕ} [NeZero L] {μ : Measure Mark} [IsProbabilityMeasure μ]
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Z : Ω → ℕ → Letter L} {K : Ω → ℕ} {t : Time}

lemma witness_mass (h : IID P (letterLaw L μ) Z) (hi : IndepFun K Z P)
    (hk : HasLaw K (poissonMeasure t) P) (ht : 0 < t) {g : Mark} (hg : 0 < μ.real {g})
    {w : List (Letter L)} (hw : ∀ a ∈ w, a.2 = g) :
    0 < P.real {ω | stoppedWord K Z ω = w} := by
  let E := {ω | K ω = w.length ∧ (fun j : Fin w.length => Z ω j.val) ∈ ({w.get} : Set _)}
  have he : E ⊆ {ω | stoppedWord K Z ω = w} := by
    rintro ω ⟨h₁,h₂⟩
    change (fun j : Fin w.length => Z ω j.val) = w.get at h₂
    change stoppedWord K Z ω = w
    rw [stoppedWord,h₁,prefix_list,h₂,List.ofFn_get]
  apply lt_of_lt_of_le _ (measureReal_mono he)
  rw [measureReal_def, show P E = _ from h.prefix_joint hi hk w.length {w.get},
    ENNReal.toReal_mul, Measure.pi_singleton, ENNReal.toReal_prod]
  refine mul_pos (poissonMeasure_real_singleton_pos _ ht) (Finset.prod_pos fun j _ => ?_)
  rw [← measureReal_def, letter_mass, hw (w.get j) (List.get_mem _ _)]
  exact div_pos hg (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne L))

/-- Independence would leave the probability of exceeding four unchanged
when every letter hitting the right site is removed. -/
lemma unchanged (ha : Admissible L μ) (h : IID P (letterLaw L μ) Z)
    (hi : IndepFun K Z P) (mk : Measurable K) (hk : HasLaw K (poissonMeasure t) P)
    (x : ZMod L)
    (hind : IndepFun (fun ω => height (Z ω) (K ω) x) (fun ω => height (Z ω) (K ω) (x+1)) P) :
    P.real {ω | 4 < run (stoppedWord K Z ω) 0 x ∧
      ¬ 4 < run (trim (hits (x+1)) (stoppedWord K Z ω)) 0 x} = 0 := by
  let W := stoppedWord K Z
  let D := hits (x+1)
  let A : Set (List (Letter L)) := {w | 4 < run w 0 x}
  let B := {ω | W ω ∈ A}
  let F := {ω | trim D (W ω) ∈ A}
  let C := {ω | clear D (W ω)}
  let E := {ω | run (W ω) 0 (x+1) = 0}
  have hf : ∀ᵐ ω ∂P, Fits (W ω) := (h.fits_ae ha).mono fun ω hw => hw (K ω)
  have he : C =ᵐ[P] E := by
    filter_upwards [hf] with ω hw
    exact (zero_iff (x+1) hw).symm
  have hi' : P.real (C ∩ B) = P.real C * P.real B := by
    have hei : C ∩ B =ᵐ[P] E ∩ B := by
      filter_upwards [he] with ω hw
      exact and_congr_left' hw
    rw [measureReal_congr hei, measureReal_congr he]
    have e := hind.symm.measure_inter_preimage_eq_mul {0} (Ioi 4)
      (measurableSet_singleton 0) measurableSet_Ioi
    simp only [measureReal_def, ← ENNReal.toReal_mul]
    exact congrArg ENNReal.toReal e
  have hn : 1 = P.real C * factor t ((letterLaw L μ).real D) := by
    simpa only [mem_univ,and_true,ofPred_true,probReal_univ] using trim_mass h hi mk hk D univ
  have eq : P.real F = P.real B := by
    calc
      P.real F = P.real (C ∩ B) * factor t ((letterLaw L μ).real D) := trim_mass h hi mk hk D A
      _ = P.real B := by rw [hi',mul_right_comm,← hn,one_mul]
  have hs : P.real (B ∩ F) = P.real F := by
    apply measureReal_congr
    filter_upwards [hf] with ω hw
    exact ⟨fun h => h.2, fun hω => ⟨lt_of_lt_of_le hω (trim_le D hw x),hω⟩⟩
  have mF : MeasurableSet F := prefix_meas mk h.1 {w | trim D w ∈ A}
  have hp := measureReal_sdiff_add_inter (μ := P) (s := B) mF
  rw [hs,eq] at hp
  exact add_right_cancel (hp.trans (zero_add _).symm)

lemma dependent (ha : Admissible L μ) (h : IID P (letterLaw L μ) Z)
    (hi : IndepFun K Z P) (mk : Measurable K) (hk : HasLaw K (poissonMeasure t) P)
    (ht : 0 < t) (hp : 0 < interactionMass μ) (x : ZMod L) :
    ¬ IndepFun (fun ω => height (Z ω) (K ω) x) (fun ω => height (Z ω) (K ω) (x+1)) P := by
  intro hind
  obtain ⟨g,hg,hpos⟩ := Cell.interacting_atom (μ := μ) (pos_of_ne_zero fun hz =>
    hp.ne' ((measureReal_eq_zero_iff (measure_ne_top μ _)).mpr hz))
  obtain ⟨w,hw,hx,hx'⟩ := strict_word x hg
    (ha.2 g fun e => hpos.ne' ((measureReal_eq_zero_iff (measure_ne_top μ _)).mpr e))
  apply (witness_mass h hi hk ht hpos hw).not_ge
  rw [← unchanged ha h hi mk hk x hind]
  refine measureReal_mono ?_
  rintro ω (he : stoppedWord K Z ω = w)
  simp only [mem_ofPred_eq, he]
  exact ⟨hx,hx'.not_gt⟩

end TetrominoDeposition.Later.Basic.Columns
