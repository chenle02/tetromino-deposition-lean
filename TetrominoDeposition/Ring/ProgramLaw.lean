/-
Le Chen. The slot pattern is measurable and its law does not depend on the splitting
parameter. Book, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.SplittingTarget
public import TetrominoDeposition.Cell.Sites
public import TetrominoDeposition.Ring.DiscreteMean

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Ring

open Graphical

variable {M : ℕ} [NeZero M]

local instance programSpace (M : ℕ) : MeasurableSpace (Program M) := ⊤
local instance programSingleton (M : ℕ) : MeasurableSingletonClass (Program M) :=
  ⟨fun _ => trivial⟩

lemma program_meas (T : Time) (D : List (Background M)) :
    Measurable (fun K : Time → ℕ => program K T 0 D) := by
  have h (D : List (Background M)) :
      Measurable (fun p : (Time → ℕ) × ℕ => program p.1 T p.2 D) := by
    induction D with
    | nil =>
      exact (measurable_of_countable (fun n : ℕ => List.replicate n (none : Option (List (Letter M)))))
        |>.comp (measurable_fst.eval.sub measurable_snd)
    | cons d D ih =>
      let f := fun p : ℕ × Program M => List.replicate p.1 none ++ some (fixedGroup d) :: p.2
      have m : Measurable (fun p : (Time → ℕ) × ℕ => (p.1,p.1 d.1)) :=
        measurable_fst.prodMk measurable_fst.eval
      exact (measurable_of_countable f).comp
        ((measurable_fst.eval.sub measurable_snd).prodMk (ih.comp m))
  exact (h D).comp (measurable_id.prodMk measurable_const)

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω}
  {Q : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
  {N : Ω → Counts} {N' : Ω' → Counts}

omit [IsProbabilityMeasure Q] in
lemma total_identDistrib (M : ℕ) [NeZero M] (hn : RateOne P N) (hn' : RateOne Q N') :
    IdentDistrib (total ∘ (sites M ∘ N)) (total ∘ (sites M ∘ N')) P Q := by
  have h : IdentDistrib N N' P Q := Cell.independent_family hn.2.2.1 hn'.2.2.1
    (fun _ => hn.1.eval) (fun _ => hn'.1.eval) (fun i => Cell.site_law hn hn' i i)
  exact h.comp ((total_meas M).comp (sites_meas M))

omit [NeZero M] in
private lemma remaining_slots {K : Time → ℕ} (hk : Monotone K) (T : Time)
    (j : ℕ) (D : List (Background M)) (ho : D.Pairwise (fun d e => d.1 < e.1))
    (ht : ∀ d ∈ D, d.1 ≤ T) (hj : ∀ d ∈ D, j ≤ K d.1) :
    (program K T j D).countP Option.isNone = K T - j := by
  induction D generalizing j with
  | nil => simp [program,List.countP_replicate]
  | cons d D ih =>
    obtain ⟨h₁,h₂⟩ := List.pairwise_cons.mp ho
    have he := ih (K d.1) h₂ (fun e h => ht e (List.mem_cons_of_mem _ h))
      (fun e h => hk (h₁ e h).le)
    have hl := hk (ht d List.mem_cons_self)
    have hr := hj d List.mem_cons_self
    rw [program,List.countP_append,List.countP_replicate,List.countP_cons,he]
    simp only [Option.isNone_none,Option.isNone_some,ite_true,Bool.false_eq_true,ite_false,
      Nat.add_zero]
    omega

/-- Every base jump through the horizon consumes one slot. This also applies
to a schedule truncated at any of the fixed cuts. -/
lemma program_slots {A : Set (ZMod M)} {T : Time} {D : List (Background M)}
    (hd : fixedOutside A T D) {n : Counts} (hn : regular n) :
    (program (total (sites M n)) T 0 D).countP Option.isNone = total (sites M n) T := by
  simpa only [Nat.sub_zero] using remaining_slots (total_mono M hn) T 0 D hd.2.1
    (fun d hm => (hd.2.2 d hm).1) (fun _ _ => Nat.zero_le _)

end TetrominoDeposition.Ring
