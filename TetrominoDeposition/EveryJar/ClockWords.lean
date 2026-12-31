/-
Le Chen. The reassignment of finite words: proof of `JarReassignment`. Book, Chapter 13. It follows
Cell/ReassignmentClosure.lean and its inputs, with one threshold for each mark.
-/
module

public import TetrominoDeposition.EveryJar.ClockTarget

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set

namespace TetrominoDeposition.EveryJar

open Graphical

namespace Clock

variable {d : ℤ} {L : ℕ}

lemma jar_box_eq_line {s : JarState} {w : List JarLaunch} (h : JarInside d L s w) :
    jarBoxWord d L s w = jarLineWord s w := by
  induction w generalizing s with
  | nil => rfl
  | cons z w ih =>
    have h0 := h [] z w rfl
    simp only [List.foldl_nil] at h0
    have ht : JarInside d L (jarRead s z) w := fun u a v e => h (z :: u) a v (by rw [e]; rfl)
    rw [jarBoxWord, jarLineWord, ih ht]
    congr 2
    rcases z.1 with _ | a
    · simp only [jarBoxAssign, jarAssign]; omega
    · rfl

/-- For one mark the reassignment is one to one. -/
lemma jarAssign_inj (r : ℤ) : Injective (jarAssign r) := by
  rintro (_ | a) (_ | b) h
  · rfl
  all_goals simp only [jarAssign] at h; split_ifs at h <;> first | omega | (congr 1; omega)

variable [NeZero L]

lemma jarDecode_inj : Injective (jarDecode (L := L) d) := by
  rintro ⟨x, a⟩ ⟨y, b⟩ e
  have hx := x.val_lt
  have hy := y.val_lt
  simp only [jarDecode, Prod.mk.injEq] at e
  refine Prod.ext (ZMod.val_injective L ?_) e.2
  have e1 := e.1
  change x.val = y.val
  split_ifs at e1 <;> simp only [Option.some.injEq] at e1 <;> omega

/-- On the labels of the box, clipping is a change of the threshold. -/
lemma jarBox_at (r : ℤ) (z : JarLabel L) :
    jarBoxAssign d L r (jarDecode d z).1 =
      jarAssign (max d (min r (d + L - 1))) (jarDecode d z).1 := by
  have hl := NeZero.pos L
  by_cases h : z.1.val + 1 < L
  · simp only [jarDecode, ite_eq_left h, jarBoxAssign, jarAssign]
    split_ifs <;> omega
  · simp only [jarDecode, ite_eq_right h, jarBoxAssign, jarAssign]

lemma jarBox_range (r : ℤ) (z : JarLabel L) :
    0 ≤ jarBoxAssign d L r (jarDecode d z).1 - d ∧
      jarBoxAssign d L r (jarDecode d z).1 - d < (L : ℤ) := by
  have hl := NeZero.pos L
  by_cases h : z.1.val + 1 < L
  · simp only [jarDecode, ite_eq_left h, jarBoxAssign, jarAssign]
    split_ifs <;> omega
  · simp only [jarDecode, ite_eq_right h, jarBoxAssign]
    omega

/-- The label after reassignment at the state s. -/
def jarMove (d : ℤ) (s : JarState) (z : JarLabel L) : JarLabel L :=
  (↑(jarBoxAssign d L (jarThreshold z.2 s.1 s.2) (jarDecode d z).1 - d), z.2)

lemma jarMove_at (s : JarState) (z : JarLabel L) :
    jarLocate d (jarMove d s z) =
      (jarBoxAssign d L (jarThreshold z.2 s.1 s.2) (jarDecode d z).1, z.2) := by
  have r := jarBox_range (d := d) (jarThreshold z.2 s.1 s.2) z
  simp only [jarLocate, jarMove, ZMod.val_intCast, Int.emod_eq_of_lt r.1 r.2, add_sub_cancel]

/-- First the marks agree, then the bijection of that mark applies. -/
lemma jarMove_inj (s : JarState) : Injective (jarMove (L := L) d s) := by
  intro x y e
  have q := congrArg (jarLocate d) e
  rw [jarMove_at, jarMove_at, Prod.mk.injEq] at q
  obtain ⟨q1, q2⟩ := q
  rw [q2, jarBox_at, jarBox_at] at q1
  exact jarDecode_inj (Prod.ext (jarAssign_inj _ q1) q2)

/-- The word after reassignment. The state is that of the ordinary search. -/
def jarTravel (d : ℤ) : ∀ {m : ℕ}, JarState → (Fin m → JarLabel L) → Fin m → JarLabel L
  | 0, _, x => x
  | _ + 1, s, x =>
    Fin.cons (jarMove d s (x 0)) (jarTravel d (jarRead s (jarDecode d (x 0))) fun i => x i.succ)

variable {m : ℕ}

omit [NeZero L] in
lemma jarTravel_zero (s : JarState) (x : Fin (m + 1) → JarLabel L) :
    jarTravel d s x 0 = jarMove d s (x 0) := by rw [jarTravel, Fin.cons_zero]

omit [NeZero L] in
lemma jarTravel_succ (s : JarState) (x : Fin (m + 1) → JarLabel L) (i : Fin m) :
    jarTravel d s x i.succ =
      jarTravel d (jarRead s (jarDecode d (x 0))) (fun j => x j.succ) i := by
  rw [jarTravel, Fin.cons_succ]

lemma jarTravel_inj (s : JarState) : Injective (jarTravel (L := L) (m := m) d s) := by
  induction m generalizing s with
  | zero => exact fun _ _ _ => Subsingleton.elim _ _
  | succ m ih =>
    intro x y he
    have hz := congrFun he 0
    rw [jarTravel_zero, jarTravel_zero] at hz
    have f := jarMove_inj s hz
    have q : (fun i : Fin m => x i.succ) = fun i => y i.succ := by
      apply ih (jarRead s (jarDecode d (x 0)))
      funext i
      rw [← jarTravel_succ, he, jarTravel_succ, f]
    funext i
    exact Fin.cases f (congrFun q) i

omit [NeZero L] in
lemma jarTravel_mark (s : JarState) (x : Fin m → JarLabel L) (i : Fin m) :
    (jarTravel d s x i).2 = (x i).2 := by
  induction m generalizing s with
  | zero => exact Fin.elim0 i
  | succ m ih =>
    cases i using Fin.cases with
    | zero => rw [jarTravel_zero]; rfl
    | succ i => rw [jarTravel_succ]; exact ih _ _ _

lemma jarTravel_word (s : JarState) (x : Fin m → JarLabel L) :
    (List.ofFn (jarTravel d s x)).map (jarLocate d) =
      jarBoxWord d L s ((List.ofFn x).map (jarDecode d)) := by
  induction m generalizing s with
  | zero => simp [jarBoxWord]
  | succ m ih =>
    simp only [List.ofFn_succ, List.map_cons, jarBoxWord, jarTravel_zero, jarTravel_succ,
      jarMove_at]
    rw [ih (jarRead s (jarDecode d (x 0)))]
    rfl

instance jarLabelLaw_prob (μ : Measure Mark) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (jarLabelLaw L μ) := by
  unfold jarLabelLaw; infer_instance

/-- The mass of a label depends on its mark alone. -/
lemma jarLabel_atom (μ : Measure Mark) [IsProbabilityMeasure μ] {x y : JarLabel L}
    (e : x.2 = y.2) : jarLabelLaw L μ {x} = jarLabelLaw L μ {y} := by
  obtain ⟨i, a⟩ := x
  obtain ⟨j, b⟩ := y
  change a = b at e
  subst b
  have key (l : ZMod L) :
      jarLabelLaw L μ {(l, a)} = uniformOn (univ : Set (ZMod L)) {l} * μ {a} := by
    rw [jarLabelLaw, ← Measure.prod_prod, singleton_prod_singleton]
  rw [key, key, uniformOn_univ, uniformOn_univ]
  simp

/-- A permutation of the words that keeps the marks preserves the product law. -/
lemma jarPerm_law (μ : Measure Mark) [IsProbabilityMeasure μ]
    (π : Equiv.Perm (Fin m → JarLabel L)) (h : ∀ x i, (π x i).2 = (x i).2) :
    MeasurePreserving π (Measure.pi fun _ : Fin m => jarLabelLaw L μ)
      (Measure.pi fun _ : Fin m => jarLabelLaw L μ) := by
  have hm : Measurable π := measurable_of_countable _
  refine ⟨hm, Measure.ext_of_singleton fun x => ?_⟩
  have q : π ⁻¹' {x} = {π.symm x} := by
    ext y
    simp [Equiv.eq_symm_apply]
  rw [Measure.map_apply hm (measurableSet_singleton x), q, Measure.pi_singleton,
    Measure.pi_singleton]
  refine Finset.prod_congr rfl fun i _ => jarLabel_atom μ ?_
  simpa only [Equiv.apply_symm_apply] using (h (π.symm x) i).symm

end Clock

open Clock

/-- **The reassignment of finite words.** -/
theorem jar_reassignment : JarReassignment := by
  intro L _ d s
  refine ⟨fun w h => jar_box_eq_line h, fun m => ?_⟩
  let π : Equiv.Perm (Fin m → JarLabel L) :=
    Equiv.ofBijective (jarTravel d s) (Finite.injective_iff_bijective.mp (jarTravel_inj s))
  exact ⟨π, fun x => ⟨jarTravel_word s x, jarTravel_mark s x⟩,
    fun μ _ => jarPerm_law μ π (jarTravel_mark s)⟩

end TetrominoDeposition.EveryJar
