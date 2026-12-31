/-
Le Chen. L:word-projection. All interleavings of a prescribed subsequence, by the first
letter. Book, Chapter 7.
-/
module

public import TetrominoDeposition.FiniteRing.WordProjection.Filter

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TetrominoDeposition.FiniteRing.Test

open MeasureTheory ProbabilityTheory Graphical TetrominoDeposition.Ring

variable {L : ℕ} [NeZero L] {μ : Measure Mark} [IsProbabilityMeasure μ]
  {r : Letter L → Bool} {a : Letter L} {u : List (Letter L)}

private lemma step (ha : r a = true) (F : List (Letter L) → ℝ) (k : ℕ) :
    avg L μ (k+1) (matchList r (a::u) F) =
    (μ.real {a.2}/L) * avg L μ k (matchList r u F) +
      ∫ b, (if r b then 0 else avg L μ k (matchList r (a::u) (fun w => F (b::w))))
        ∂letterLaw L μ := by
  let p := avg L μ k (matchList r u F)
  let A := ({a} : Set (Letter L)).indicator (fun _ => p)
  let B (b : Letter L) :=
    if r b then 0 else avg L μ k (matchList r (a::u) (fun w => F (b::w)))
  have e (b : Letter L) :
      avg L μ k (fun w => matchList r (a::u) F (b::w)) = A b + B b := by
    by_cases hb : b = a
    · subst b
      unfold A B
      rw [Set.indicator_of_mem (Set.mem_singleton _),ite_eq_left ha,add_zero]
      simp only [matchList,List.filter_cons,ha,ite_true,Bool.not_true,Bool.false_eq_true,
        ite_false,List.cons.injEq,true_and,p]
      rfl
    have hn : b ∉ ({a} : Set (Letter L)) := hb
    unfold A B
    rw [Set.indicator_of_notMem hn,zero_add]
    cases h : r b
    · simp [matchList,h]
      rfl
    · simp [matchList,h,hb,avg]
  rw [avg_head]
  simp_rw [e]
  rw [integral_add Integrable.of_finite Integrable.of_finite]
  dsimp only [A]
  rw [integral_indicator_const _ (measurableSet_singleton a),smul_eq_mul,letter_mass]

private lemma vacant_step (r : Letter L → Bool) (F : List (Letter L) → ℝ) (n : ℕ) :
    avg L μ (n+1) (vacant r F) =
      ∫ b, (if r b then 0 else avg L μ n (vacant r (fun w => F (b::w)))) ∂letterLaw L μ := by
  rw [avg_head]
  refine integral_congr_ae (Filter.Eventually.of_forall fun b => ?_)
  cases h : r b with
  | false =>
    simp only [vacant,List.filter_cons,h,Bool.false_eq_true,ite_false]
    rfl
  | true =>
    simp only [vacant,List.filter_cons,h,ite_true,List.cons_ne_nil,ite_false,avg,integral_zero]

omit [NeZero L] in
private lemma atom_cons (μ : Measure Mark) (a : Letter L) (u : List (Letter L)) :
    atom μ (a::u) = μ.real {a.2} / L * atom μ u := by
  simp only [atom,List.length_cons,List.map_cons,List.prod_cons,pow_succ]
  ring

omit [NeZero L] in
private lemma ticket_cons (μ : Measure Mark) (a : Letter L) (u : List (Letter L)) (n : ℕ) :
    ticket μ (n+1) (a::u) = μ.real {a.2}/L * ticket μ (n+1) u + ticket μ n (a::u) := by
  simp only [ticket,atom_cons,List.length_cons]
  rw [show n+1+(u.length+1) = n+u.length+1+1 by omega,
      show n+1+u.length = n+u.length+1 by omega,
      show n+(u.length+1) = n+u.length+1 by omega, Nat.choose_succ_succ', Nat.cast_add]
  ring

/-- A fixed count replaces the Poisson time interval. The retained letters
are averaged under their original law with a test for no additional hits. -/
lemma interleave (μ : Measure Mark) [IsProbabilityMeasure μ] (r : Letter L → Bool)
    (n : ℕ) (u : List (Letter L)) (hu : ∀ a ∈ u, r a = true)
    (F : List (Letter L) → ℝ) :
    avg L μ (n+u.length) (matchList r u F) =
      ticket μ n u * avg L μ n (vacant r F) := by
  induction n generalizing u F with
  | zero =>
    induction u with
    | nil => simp [match_nil,ticket,atom]
    | cons a u ih =>
      have ha := hu a (by simp)
      have ht : ∀ b ∈ u, r b = true := fun b hb => hu b (List.mem_cons_of_mem _ hb)
      rw [List.length_cons,Nat.add_succ,step ha,ih ht]
      have short (b : Letter L) :
          avg L μ u.length (matchList r (a::u) (fun w => F (b::w))) = 0 :=
        match_short _ _ _ _ (by simp)
      simp only [short,ite_self,integral_zero,add_zero,ticket,atom_cons,List.length_cons,
        zero_add,Nat.choose_self,Nat.cast_one,one_mul,mul_assoc]
  | succ n outer =>
    induction u with
    | nil => simp [match_nil,ticket,atom]
    | cons a u inner =>
      have ha := hu a (by simp)
      have ht : ∀ b ∈ u, r b = true := fun b hb => hu b (List.mem_cons_of_mem _ hb)
      rw [List.length_cons,Nat.add_succ,step ha,inner ht]
      have pull (b : Letter L) : (if r b then (0 : ℝ) else
          avg L μ (n+1+u.length) (matchList r (a::u) (fun w => F (b::w)))) =
          ticket μ n (a::u) * (if r b then 0 else
            avg L μ n (vacant r (fun w => F (b::w)))) := by
        rw [show n+1+u.length = n+(a::u).length by rw [List.length_cons]; omega,outer _ hu]
        split <;> simp
      simp_rw [pull]
      rw [integral_const_mul,← vacant_step,ticket_cons]
      ring

end TetrominoDeposition.FiniteRing.Test
