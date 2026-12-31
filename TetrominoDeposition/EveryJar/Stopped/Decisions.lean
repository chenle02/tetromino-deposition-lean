/-
Le Chen. T:line-variance (c), L:jar-law, Step 1. The decisions in a finite box. Given
the candidates they are the finite stopped experiment, for every nonnegative test of the
output bits. Book, Chapter 13.
-/
module

public import TetrominoDeposition.EveryJar.Stopped.Eligible
public import TetrominoDeposition.Cell.ChronologyClosure

@[expose] public section
noncomputable section

set_option autoImplicit false

open Set

namespace TetrominoDeposition.EveryJar

open Graphical Cell Cell.Retention

variable {X : JarHistory} {K L : Bits} {T : Time} {J A D : List Slot} {z : Slot}
  {Λ : Finset ℤ} {x : TrialField} {δ : unitInterval}

/-- An output is true only by its first bit, or by an accepted rule and its second bit. -/
def justified : List Rule → List Bool → List Trial → List Bool → Prop
  | [], _, [], [] => True
  | e :: es, p, b :: bs, a :: ys =>
    (a = true → b.1 = true ∨ e p = true ∧ b.2 = true) ∧ justified es (a :: p) bs ys
  | _, _, _, _ => False

lemma justified_path (d : ℝ) (R : List Rule) (y : State) (l : List Trial)
    (hl : l.length = R.length) :
    ∃ out, (run d true R y l).past.reverse = y.past.reverse ++ out ∧
      justified R y.past l out := by
  induction R generalizing l y with
  | nil =>
    obtain rfl := List.length_eq_zero_iff.mp hl
    exact ⟨[], by simp [run], trivial⟩
  | cons e R ih =>
    cases l with
    | nil => simp at hl
    | cons b l =>
      let a := b.1 || (true && active e y && b.2)
      obtain ⟨ys, hy, hr⟩ := ih (advance d e y a) l (Nat.succ.inj hl)
      refine ⟨a :: ys, ?_, fun ha => ?_, hr⟩
      · rw [run, hy]
        simp [advance]
      · have : b.1 = true ∨ (e y.past = true ∧ y.density < 2) ∧ b.2 = true := by
          simpa [a, active] using ha
        exact this.imp_right fun h => ⟨h.1.1, h.2⟩

/-- On its own outputs the rule is the test in the history that these outputs keep. -/
lemma jarRule_eq (h : chronology Λ 0 T X.1 J) (hX : good X.1) (hJ : J = A ++ z :: D)
    (hout : ∀ i, i ∉ J → L i = K i) :
    jarRule T X J K z (A.map L).reverse = jarSlot T X L z := by
  change jarSlot T X (writeMask J K (A.map L).reverse.reverse) z = _
  rw [List.reverse_reverse]
  exact jarTest_past hX (h.mask hX hJ hout) z.1

lemma jarDecision_path (δ : unitInterval) (T : Time) (X : JarHistory) (J : List Slot)
    (x : TrialField) :
    let y := jarDecision δ T X J x
    let R := J.map (jarRule T X J (exteriorMask J (keepMask x)))
    respects (y.density < 2) R [] (J.map x) y.past.reverse ∧
      justified R [] (J.map x) y.past.reverse := by
  intro y R
  have hl : (J.map x).length = R.length := by simp [R]
  refine ⟨(trial_path δ.2.1 δ.2.2 hl).2.2.2.2.2, ?_⟩
  obtain ⟨out, he, hj⟩ := justified_path (δ : ℝ) R initial (J.map x) hl
  change y.past.reverse = out at he
  exact he.symm ▸ hj

lemma jarChanged_out (δ : unitInterval) (T : Time) (X : JarHistory) (x : TrialField)
    (hz : z ∉ J) : jarChanged δ T X J x z = keepMask x z := by
  rw [jarChanged, write_out hz]
  simp [exteriorMask, hz]

lemma jarChanged_read (hd : J.Nodup) (δ : unitInterval) (T : Time) (X : JarHistory)
    (x : TrialField) :
    J.map (jarChanged δ T X J x) = (jarDecision δ T X J x).past.reverse := by
  apply write_in hd
  simpa only [List.length_map] using respects_len (jarDecision_path δ T X J x).1

lemma jarSlots_path (h : chronology Λ 0 T X.1 J) (hX : good X.1)
    (hout : ∀ i, i ∉ J → L i = K i) (live : Prop) (hJ : J = A ++ D)
    (hr : respects live (D.map (jarRule T X J K)) (A.map L).reverse (D.map x) (D.map L))
    (hj : justified (D.map (jarRule T X J K)) (A.map L).reverse (D.map x) (D.map L)) :
    ∀ z ∈ D, (keepMask x z = true → L z = true) ∧
      (L z = true → keepMask x z = true ∨ jarSlot T X L z = true ∧ extraMask x z = true) ∧
      (live → jarSlot T X L z = true → extraMask x z = true → L z = true) := by
  induction D generalizing A with
  | nil => simp
  | cons j D ih =>
    rw [List.map_cons, List.map_cons, List.map_cons] at hr hj
    obtain ⟨h₁, h₂, h₃⟩ := hr
    obtain ⟨h₄, h₅⟩ := hj
    rw [jarRule_eq h hX hJ hout] at h₂ h₄
    have he : J = (A ++ [j]) ++ D := by simp [hJ]
    have h₆ := ih he (by simpa using h₃) (by simpa using h₅)
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · exact ⟨h₁, h₄, h₂⟩
    · exact h₆ z hz

lemma jarChanged_rule (h : chronology Λ 0 T X.1 J) (hX : good X.1) (δ : unitInterval)
    (x : TrialField) (z : Slot) :
    let M := jarChanged δ T X J x
    (keepMask x z = true → M z = true) ∧
    (M z = true → keepMask x z = true ∨
      z ∈ J ∧ extraMask x z = true ∧ jarSlot T X M z = true) ∧
    (jarStopped δ T X J x = false → z ∈ J → extraMask x z = true →
      jarSlot T X M z = true → M z = true) := by
  intro M
  by_cases hz : z ∈ J
  · obtain ⟨hr, hj⟩ := jarDecision_path δ T X J x
    rw [← jarChanged_read h.distinct] at hr hj
    obtain ⟨h₁, h₂, h₃⟩ := jarSlots_path h hX (L := M) (K := exteriorMask J (keepMask x))
      (fun i hi => by simp [M, jarChanged_out δ T X x hi, exteriorMask, hi])
      _ (A := []) (D := J) rfl hr hj z hz
    refine ⟨h₁, fun hm => (h₂ hm).imp_right fun q => ⟨hz, q.2, q.1⟩, fun hs _ he hc => ?_⟩
    exact h₃ (by simpa [jarStopped] using hs) hc he
  · have he : M z = keepMask x z := jarChanged_out δ T X x hz
    exact ⟨he.trans, fun hm => .inl (he.symm.trans hm), fun _ hj => (hz hj).elim⟩

lemma jarCount_run (h : chronology Λ 0 T X.1 J) (hX : good X.1) (d : ℝ) (hJ : J = A ++ D)
    (hout : ∀ i, i ∉ J → keepMask x i = K i) (y : State)
    (hy : y.past = (A.map (keepMask x)).reverse) :
    (run d false (D.map (jarRule T X J K)) y (D.map x)).eligible =
      y.eligible + jarEligibleCount T X D x := by
  induction D generalizing A y with
  | nil => simp [jarEligibleCount, run]
  | cons z D ih =>
    let e := jarRule T X J K z
    let y' := advance d e y (keepMask x z)
    have he : J = (A ++ [z]) ++ D := by simp [hJ]
    have hy' : y'.past = ((A ++ [z]).map (keepMask x)).reverse := by
      simp [y', advance, hy]
    have hr : e y.past = jarSlot T X (keepMask x) z := by
      rw [hy]
      exact jarRule_eq h hX hJ hout
    simp only [List.map_cons, run, Bool.false_and, Bool.or_false]
    refine (ih he y' hy').trans ?_
    change y.eligible + (if e y.past then 1 else 0) + _ = _
    rw [hr]
    cases hc : jarSlot T X (keepMask x) z <;> simp [jarEligibleCount, hc]
    omega

lemma jarBox_represents (h : chronology Λ 0 T X.1 J) (hX : good X.1) (δ : unitInterval)
    (G : Bits → ℝ) (hg : ∀ K, 0 ≤ G K) :
    Represents δ J (G ∘ keepMask) (G ∘ jarChanged δ T X J)
      (fun x => (jarEligibleCount T X J x : ℝ))
      (fun x => if jarStopped δ T X J x then 1 else 0) := by
  intro x
  let K := exteriorMask J (keepMask x)
  let R := J.map (jarRule T X J K)
  have hl : R.length = J.length := List.length_map _
  refine ⟨R, fun y => G (writeMask J K y.past.reverse), hl, ?_⟩
  intro l hn a o y
  have h₁ : exteriorMask J (keepMask y) = K := fill_exterior J x l
  have h₂ : J.map y = l := fill_in h.distinct x l (hn.trans hl)
  have h₃ : jarDecision δ T X J y = a := by rw [jarDecision, h₁, h₂]
  have h₄ : writeMask J K o.past.reverse = keepMask y := by
    have hb : o.past.reverse = J.map (keepMask y) := by
      change (run (δ : ℝ) false R initial l).past.reverse = _
      rw [ordinary_bits _ _ hn, ← h₂]
      simp [initial, keepMask, Function.comp_def]
    rw [hb, ← h₁]
    exact rewrite_mask h.distinct _
  have h₅ : o.eligible = jarEligibleCount T X J y := by
    have := jarCount_run h hX (δ : ℝ) (x := y) (A := []) (D := J) (K := K) rfl
      (fun i hi => by rw [← h₁]; simp [exteriorMask, hi]) initial rfl
    rw [h₂] at this
    exact this.trans (Nat.zero_add _)
  refine ⟨hg _, congrArg G h₄.symm, ?_, congrArg Nat.cast h₅.symm, ?_⟩
  · simp only [Function.comp_apply, jarChanged, h₁, h₃]
  · simp only [jarStopped, h₃, decide_eq_true_eq]

theorem jarDecisions : JarDecisions := by
  intro Λ T X hX J h δ M
  exact ⟨jarChanged_rule h hX δ, jarBox_represents h hX δ⟩

end TetrominoDeposition.EveryJar
