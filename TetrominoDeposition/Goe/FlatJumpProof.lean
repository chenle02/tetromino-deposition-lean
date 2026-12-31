/-
Le Chen. Proof of `JumpTimeCdf`: the coins of the flat exclusion process and the fair
geometric weights give the same law to the number of jumps. Both processes update one particle
at a time. A state keeps, for each particle, its number of jumps and the number of failed
attempts since the last one. On the side of the weights we keep, for one history of updates,
the set of weights that give this history. It is a product set. The set of all weights that
lead to a state need not be one, since several histories can end there. One attempt cuts the
set of the history into two halves of equal probability, so the attempt is a fair coin.
-/
module

public import TetrominoDeposition.Goe.FlatJumpTarget

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Function

namespace TetrominoDeposition.Goe
namespace JumpTime

/-! ### One particle at a time -/

/-- For each particle: jumps so far, failed attempts since the last jump. -/
private abbrev St := ℕ → ℕ × ℕ

/-- Particle r may attempt a jump. Particle r - 1 is updated already. -/
private def Free (r : ℕ) (s : St) : Prop := r = 0 ∨ (s r).1 ≤ (s (r - 1)).1

open Classical in
/-- One update of particle r with the outcome b. -/
private noncomputable def step (r : ℕ) (b : Bool) (s : St) : St :=
  if Free r s then update s r (if b then ((s r).1 + 1, 0) else ((s r).1, (s r).2 + 1)) else s

private lemma step_ne {r q : ℕ} (h : q ≠ r) (b : Bool) (s : St) : step r b s q = s q := by
  unfold step; split_ifs <;> simp [h]

/-- The updates in the order of a list, with the outcomes read from the weights. -/
private noncomputable def run (W : ℕ × ℕ → ℕ) : List ℕ → St → St
  | [], s => s
  | r :: L, s => run W L (step r (decide (W (r, (s r).1) = (s r).2)) s)

open Classical in
/-- The probability of A after the updates of a list, for fair coins. -/
private noncomputable def val (A : Set St) : List ℕ → St → ℝ
  | [], s => if s ∈ A then 1 else 0
  | r :: L, s => (val A L (step r true s) + val A L (step r false s)) / 2

private lemma run_append (W : ℕ × ℕ → ℕ) (L M : List ℕ) (s : St) :
    run W (L ++ M) s = run W M (run W L s) := by
  induction L generalizing s with
  | nil => rfl
  | cons r L ih => exact ih _

/-! ### The weights -/

section Weights

variable {T : Type} [MeasurableSpace T] {μ : Measure T} [IsProbabilityMeasure μ]
  {W : T → ℕ × ℕ → ℕ}

/-- The weights satisfy the constraint B. -/
private def con (W : T → ℕ × ℕ → ℕ) (B : ℕ × ℕ → Set ℕ) : Set T := {τ | ∀ u, W τ u ∈ B u}

omit [MeasurableSpace T] in
private lemma mem_con_update {B : ℕ × ℕ → Set ℕ} {q : ℕ × ℕ} {C : Set ℕ} {τ : T} :
    τ ∈ con W (update B q C) ↔ W τ q ∈ C ∧ ∀ u, u ≠ q → W τ u ∈ B u := by
  simp only [con, mem_ofPred_eq]
  exact forall_update_iff B fun u X => W τ u ∈ X

omit [MeasurableSpace T] in
private lemma mem_con {B : ℕ × ℕ → Set ℕ} (q : ℕ × ℕ) {τ : T} :
    τ ∈ con W B ↔ W τ q ∈ B q ∧ ∀ u, u ≠ q → W τ u ∈ B u := by
  rw [← mem_con_update, update_eq_self]

omit [IsProbabilityMeasure μ] in
private lemma con_prod (hlaw : ∀ u, HasLaw (fun τ => W τ u) (geometricMeasure Geo.half) μ)
    (hind : iIndepFun (fun u τ => W τ u) μ) (S : Finset (ℕ × ℕ)) {B : ℕ × ℕ → Set ℕ}
    (hS : ∀ u, u ∉ S → B u = univ) :
    μ.real (con W B) = ∏ u ∈ S, (geometricMeasure Geo.half).real (B u) := by
  have h1 : con W B = ⋂ u ∈ S, (fun τ => W τ u) ⁻¹' B u := by
    ext τ
    simp only [con, mem_ofPred_eq, mem_iInter, mem_preimage]
    refine ⟨fun h u _ => h u, fun h u => ?_⟩
    by_cases hu : u ∈ S
    · exact h u hu
    · rw [hS u hu]; trivial
  rw [h1, measureReal_def, hind.measure_inter_preimage_eq_mul S fun _ _ => .of_discrete,
    ENNReal.toReal_prod]
  refine Finset.prod_congr rfl fun u _ => ?_
  rw [← (hlaw u).map_eq, measureReal_def, Measure.map_apply_of_aemeasurable (hlaw u).aemeasurable
    .of_discrete]

private lemma half_ne : Geo.half ≠ 0 := by
  intro h
  have := congrArg Subtype.val h
  norm_num [Geo.half] at this

private lemma geo_point (a : ℕ) :
    (geometricMeasure Geo.half).real {a} = (1 / 2 : ℝ) ^ (a + 1) := by
  rw [geometricMeasure_real_singleton half_ne, pow_succ]
  norm_num [Geo.half]

private lemma geo_tail (a : ℕ) :
    (geometricMeasure Geo.half).real (Ici a) = (1 / 2 : ℝ) ^ a := by
  induction a with
  | zero => simp
  | succ a ih =>
    have h : Ici a = {a} ∪ Ici (a + 1) := by
      ext x; simp only [mem_Ici, mem_union, mem_singleton_iff]; omega
    rw [h, measureReal_union (by simp) .of_discrete, geo_point] at ih
    rw [pow_succ] at ih ⊢
    linarith

omit [IsProbabilityMeasure μ] in
/-- An attempt halves the probability of the constraint, for both outcomes. -/
private lemma con_half (hlaw : ∀ u, HasLaw (fun τ => W τ u) (geometricMeasure Geo.half) μ)
    (hind : iIndepFun (fun u τ => W τ u) μ) {B : ℕ × ℕ → Set ℕ}
    (hB : {u | B u ≠ univ}.Finite) {q : ℕ × ℕ} {a : ℕ} (hq : B q = Ici a) {C : Set ℕ}
    (hC : (geometricMeasure Geo.half).real C = (1 / 2 : ℝ) ^ (a + 1)) :
    μ.real (con W (update B q C)) = μ.real (con W B) / 2 := by
  classical
  let S := insert q hB.toFinset
  have hS (u) (hu : u ∉ S) : B u = univ := by
    by_contra h
    exact hu (Finset.mem_insert_of_mem (hB.mem_toFinset.2 h))
  have hq' : q ∈ S := Finset.mem_insert_self _ _
  have hS' (u) (hu : u ∉ S) : update B q C u = univ := by
    rw [update_of_ne fun h => hu (by rw [h]; exact hq'), hS u hu]
  rw [con_prod hlaw hind S hS, con_prod hlaw hind S (B := update B q C) hS',
    ← Finset.mul_prod_erase S _ hq', ← Finset.mul_prod_erase S _ hq', update_self, hq, hC,
    geo_tail, pow_succ, Finset.prod_congr rfl fun u hu => by
      rw [update_of_ne (Finset.ne_of_mem_erase hu)]]
  ring

/-- The constraint B belongs to the state s: the current weight of each particle is at least the
number of failed attempts, and the later weights are free. -/
private def Fits (s : St) (B : ℕ × ℕ → Set ℕ) : Prop :=
  ∀ r, B (r, (s r).1) = Ici (s r).2 ∧ ∀ k, (s r).1 < k → B (r, k) = univ

private lemma fits_step {s : St} {B : ℕ × ℕ → Set ℕ} (h : Fits s B) {r : ℕ} (hr : Free r s) :
    Fits (step r true s) (update B (r, (s r).1) {(s r).2}) ∧
      Fits (step r false s) (update B (r, (s r).1) (Ici ((s r).2 + 1))) := by
  constructor <;> intro q <;> rcases eq_or_ne q r with rfl | hq
  · refine ⟨?_, fun k hk => ?_⟩
    · simp only [step, hr, ite_true, update_self]
      rw [update_of_ne (by simp), (h q).2 _ (Nat.lt_succ_self _)]
      ext; simp
    · simp only [step, hr, ite_true, update_self] at hk
      rw [update_of_ne (by simp; omega), (h q).2 _ (by omega)]
  · rw [step_ne hq]
    exact ⟨by rw [update_of_ne (by simp [hq]), (h q).1],
      fun k hk => by rw [update_of_ne (by simp [hq]), (h q).2 k hk]⟩
  · refine ⟨?_, fun k hk => ?_⟩
    · simp [step, hr]
    · simp only [step, hr, ite_true, update_self] at hk
      have hk' : (s q).1 < k := by simpa using hk
      rw [update_of_ne (by simp; omega), (h q).2 _ hk']
  · rw [step_ne hq]
    exact ⟨by rw [update_of_ne (by simp [hq]), (h q).1],
      fun k hk => by rw [update_of_ne (by simp [hq]), (h q).2 k hk]⟩

private lemma finite_update {B : ℕ × ℕ → Set ℕ} (hB : {u | B u ≠ univ}.Finite) (q : ℕ × ℕ)
    (C : Set ℕ) : {u | update B q C u ≠ univ}.Finite := by
  refine (hB.insert q).subset fun u hu => ?_
  by_cases h : u = q
  · exact .inl h
  · exact .inr (by simpa [h] using hu)

/-- Given the constraint of the state, the weights drive the process like fair coins. -/
private lemma run_law (hlaw : ∀ u, HasLaw (fun τ => W τ u) (geometricMeasure Geo.half) μ)
    (hind : iIndepFun (fun u τ => W τ u) μ) (hW : ∀ u, Measurable fun τ => W τ u)
    (A : Set St) (L : List ℕ) :
    ∀ (s : St) (B : ℕ × ℕ → Set ℕ), {u | B u ≠ univ}.Finite → Fits s B →
      μ.real (con W B ∩ {τ | run (W τ) L s ∈ A}) = μ.real (con W B) * val A L s := by
  induction L with
  | nil =>
    intro s B _ _
    by_cases h : s ∈ A <;> simp [run, val, h]
  | cons r L ih =>
    intro s B hB hs
    by_cases hr : Free r s
    · obtain ⟨f1, f2⟩ := fits_step hs hr
      set q := (r, (s r).1) with hq
      set a := (s r).2 with ha
      have hBq : B q = Ici a := (hs r).1
      have hD : MeasurableSet {τ | W τ q = a} := hW q (measurableSet_singleton a)
      have e1 : con W B ∩ {τ | run (W τ) (r :: L) s ∈ A} ∩ {τ | W τ q = a} =
          con W (update B q {a}) ∩ {τ | run (W τ) L (step r true s) ∈ A} := by
        ext τ
        simp only [mem_inter_iff, mem_con_update, mem_con q (B := B), hBq, mem_ofPred_eq, run,
          ← hq, ← ha, mem_Ici, mem_singleton_iff]
        constructor
        · rintro ⟨⟨⟨_, h2⟩, h3⟩, h4⟩
          exact ⟨⟨h4, h2⟩, by simpa [h4] using h3⟩
        · rintro ⟨⟨h4, h2⟩, h3⟩
          exact ⟨⟨⟨h4.ge, h2⟩, by simpa [h4] using h3⟩, h4⟩
      have e2 : (con W B ∩ {τ | run (W τ) (r :: L) s ∈ A}) \ {τ | W τ q = a} =
          con W (update B q (Ici (a + 1))) ∩ {τ | run (W τ) L (step r false s) ∈ A} := by
        ext τ
        simp only [mem_inter_iff, mem_sdiff, mem_con_update, mem_con q (B := B), hBq, mem_ofPred_eq,
          run, ← hq, ← ha, mem_Ici]
        constructor
        · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
          exact ⟨⟨by omega, h2⟩, by simpa [h4] using h3⟩
        · rintro ⟨⟨h1, h2⟩, h3⟩
          have h4 : ¬ W τ q = a := by omega
          exact ⟨⟨⟨by omega, h2⟩, by simpa [h4] using h3⟩, h4⟩
      rw [← measureReal_inter_add_sdiff hD, e1, e2, ih _ _ (finite_update hB _ _) f1,
        ih _ _ (finite_update hB _ _) f2, con_half hlaw hind hB hBq (geo_point a),
        con_half hlaw hind hB hBq (geo_tail (a + 1)), val]
      ring
    · have e (b : Bool) : step r b s = s := by simp [step, hr]
      simp only [run, val, e]
      rw [ih s B hB hs]
      ring

end Weights

/-! ### The jump times read from the weights -/

/-- The jump times of the finite system, whose first particle is never blocked. -/
private def tw (W : ℕ × ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, r => max (tw W k r + 1) (if r = 0 then 0 else tw W k (r - 1)) + W (r, k)

private lemma tw_lt (W : ℕ × ℕ → ℕ) (r : ℕ) : StrictMono fun k => tw W k r :=
  strictMono_nat_of_lt_succ fun k => by simp only [tw]; omega

/-- The entry of particle r at time n: the jumps are those with jump time at most n, and the
attempts are those since the particle was free. -/
private def Good (W : ℕ × ℕ → ℕ) (n r : ℕ) (p : ℕ × ℕ) : Prop :=
  (∀ k, k ≤ p.1 ↔ tw W k r ≤ n) ∧
    p.2 = n + 1 - max (tw W p.1 r + 1) (if r = 0 then 0 else tw W p.1 (r - 1))

private lemma good_step {W : ℕ × ℕ → ℕ} {n r : ℕ} {s : St} (h : Good W n r (s r))
    (h' : r ≠ 0 → Good W (n + 1) (r - 1) (s (r - 1))) :
    Good W (n + 1) r (step r (decide (W (r, (s r).1) = (s r).2)) s r) := by
  obtain ⟨h1, h2⟩ := h
  have mono := tw_lt W r
  have a1 := (h1 (s r).1).1 le_rfl
  have a2 : n < tw W ((s r).1 + 1) r := by
    by_contra h; exact absurd ((h1 _).2 (not_lt.1 h)) (by omega)
  have rec1 : tw W ((s r).1 + 1) r = max (tw W (s r).1 r + 1)
      (if r = 0 then 0 else tw W (s r).1 (r - 1)) + W (r, (s r).1) := rfl
  have hfree : Free r s ↔ (if r = 0 then 0 else tw W (s r).1 (r - 1)) ≤ n + 1 := by
    unfold Free
    by_cases h0 : r = 0
    · simp [h0]
    · simp only [h0, false_or, ite_false]
      exact (h' h0).1 _
  generalize he0 : (if r = 0 then 0 else tw W (s r).1 (r - 1)) = e at h2 rec1 hfree
  -- the counts for a given value of the next jump time
  have stay (h : n + 1 < tw W ((s r).1 + 1) r) : ∀ k, k ≤ (s r).1 ↔ tw W k r ≤ n + 1 := by
    refine fun k => ⟨fun hk => (mono.monotone hk).trans (a1.trans n.le_succ), fun hk => ?_⟩
    by_contra hk'
    have : tw W ((s r).1 + 1) r ≤ tw W k r := mono.monotone (by omega)
    omega
  by_cases hf : Free r s
  · have he := hfree.1 hf
    by_cases hw : W (r, (s r).1) = (s r).2
    · have hT : tw W ((s r).1 + 1) r = n + 1 := by omega
      simp only [step, hf, hw, decide_true, ite_true, update_self]
      refine ⟨fun k => ⟨fun hk => (mono.monotone hk).trans hT.le, fun hk => ?_⟩, ?_⟩
      · by_contra hk'
        have : tw W ((s r).1 + 1) r < tw W k r := mono (by omega)
        omega
      · rw [hT]; omega
    · simp only [step, hf, hw, decide_false, Bool.false_eq_true, ite_true, ite_false, update_self]
      refine ⟨stay (by omega), ?_⟩
      change (s r).2 + 1 = n + 1 + 1 -
        max (tw W (s r).1 r + 1) (if r = 0 then 0 else tw W (s r).1 (r - 1))
      rw [he0]
      omega
  · have he : n + 1 < e := by by_contra h; exact hf (hfree.2 (by omega))
    simp only [step, hf, ite_false]
    refine ⟨stay (by omega), ?_⟩
    rw [he0]
    omega

private lemma run_ne (W : ℕ × ℕ → ℕ) (L : List ℕ) (s : St) (q : ℕ) (h : q ∉ L) :
    run W L s q = s q := by
  induction L generalizing s with
  | nil => rfl
  | cons r L ih =>
    rw [List.mem_cons, not_or] at h
    rw [run, ih _ h.2, step_ne h.1]

private lemma good_range {W : ℕ × ℕ → ℕ} {n : ℕ} {s : St} {m : ℕ}
    (h : ∀ r < m, Good W n r (s r)) : ∀ r < m, Good W (n + 1) r (run W (List.range m) s r) := by
  induction m with
  | zero => intro r hr; omega
  | succ m ih =>
    intro r hr
    rw [List.range_succ, run_append]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hr with hr | rfl
    · rw [run_ne _ _ _ _ (by simp; omega)]
      exact ih (fun q hq => h q (by omega)) r hr
    · have e : run W (List.range r) s r = s r := run_ne _ _ _ _ (by simp)
      exact good_step (e.symm ▸ h r hr) fun h0 =>
        ih (fun q hq => h q (by omega)) (r - 1) (by omega)

/-- N rounds over the first m particles. -/
private def rounds (m : ℕ) : ℕ → List ℕ
  | 0 => []
  | N + 1 => rounds m N ++ List.range m

/-- No jumps and no attempts. -/
private def start : St := fun _ => (0, 0)

private lemma good_rounds (W : ℕ × ℕ → ℕ) (m N : ℕ) :
    ∀ r < m, Good W N r (run W (rounds m N) start r) := by
  induction N with
  | zero =>
    intro r _
    refine ⟨fun k => ⟨fun hk => ?_, fun hk => ((tw_lt W r).le_apply (x := k)).trans hk⟩, ?_⟩
    · obtain rfl : k = 0 := Nat.le_zero.1 hk
      exact le_rfl
    · simp [rounds, run, start, tw]
  | succ N ih =>
    rw [rounds, run_append]
    exact good_range ih

/-! ### The coins -/

/-- One round of the first m particles with the coins e. -/
private noncomputable def sweep : (m : ℕ) → (Fin m → Bool) → St → St
  | 0, _, s => s
  | m + 1, e, s => step m (e (Fin.last m)) (sweep m (fun i => e i.castSucc) s)

/-- N rounds of the first m particles with the coins c. -/
private noncomputable def sweeps (m : ℕ) : (N : ℕ) → (Fin N → Fin m → Bool) → St → St
  | 0, _, s => s
  | N + 1, c, s => sweep m (c (Fin.last N)) (sweeps m N (fun i => c i.castSucc) s)

private lemma val_sweep (A : Set St) (m : ℕ) : ∀ (L : List ℕ) (s : St),
    val A (List.range m ++ L) s = (∑ e : Fin m → Bool, val A L (sweep m e s)) / 2 ^ m := by
  induction m with
  | zero => intro L s; simp [sweep]
  | succ m ih =>
    intro L s
    rw [List.range_succ, List.append_assoc, List.singleton_append, ih,
      ← (Fin.snocEquiv fun _ => Bool).sum_comp, Fintype.sum_prod_type_right]
    simp only [val, sweep, Fin.snocEquiv, Equiv.coe_fn_mk, Fin.snoc_castSucc, Fin.snoc_last,
      Fintype.sum_bool]
    rw [← Finset.sum_div, div_div, pow_succ']

private lemma val_rounds (A : Set St) (m N : ℕ) : ∀ (L : List ℕ) (s : St),
    val A (rounds m N ++ L) s =
      (∑ c : Fin N → Fin m → Bool, val A L (sweeps m N c s)) / 2 ^ (N * m) := by
  induction N with
  | zero => intro L s; simp [sweeps, rounds]
  | succ N ih =>
    intro L s
    rw [rounds, List.append_assoc, ih, ← (Fin.snocEquiv fun _ => Fin m → Bool).sum_comp,
      Fintype.sum_prod_type_right]
    simp only [val_sweep, sweeps, Fin.snocEquiv, Equiv.coe_fn_mk, Fin.snoc_castSucc,
      Fin.snoc_last]
    rw [← Finset.sum_div, div_div, ← pow_add, add_comm m, Nat.succ_mul]

private lemma sweep_ne (m : ℕ) (e : Fin m → Bool) (s : St) (q : ℕ) (h : m ≤ q) :
    sweep m e s q = s q := by
  induction m with
  | zero => rfl
  | succ m ih => rw [sweep, step_ne (by omega), ih _ (by omega)]

private lemma at_castSucc {m : ℕ} (x : Fin (m + 1) → ℤ) (e : Fin (m + 1) → Bool) (k : ℕ)
    (h : k < m) : AiryFdd.seqTasepAt x e k (h.trans m.lt_succ_self) =
      AiryFdd.seqTasepAt (fun i => x i.castSucc) (fun i => e i.castSucc) k h := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [AiryFdd.seqTasepAt, ih (by omega)]; rfl

/-- One round is one step of the exclusion process started two sites apart. -/
private lemma sweep_at {y : ℕ → ℤ} (hy : ∀ k, y (k + 1) = y k - 2) (m : ℕ) :
    ∀ (x : Fin m → ℤ) (e : Fin m → Bool) (s : St), (∀ i : Fin m, x i = y i + (s i).1) →
      ∀ k (h : k < m), AiryFdd.seqTasepAt x e k h = y k + (sweep m e s k).1 := by
  induction m with
  | zero => intro x e s _ k h; omega
  | succ m ih =>
    intro x e s hx k h
    rcases Nat.lt_succ_iff_lt_or_eq.1 h with h' | rfl
    · rw [at_castSucc x e k h', ih _ _ s (fun i => hx i.castSucc) k h', sweep,
        step_ne (by omega)]
    · have e0 := sweep_ne k (fun i => e i.castSucc) s k le_rfl
      have hx' : x ⟨k, h⟩ = y k + (s k).1 := hx ⟨k, h⟩
      cases k with
      | zero =>
        have hf : Free 0 (sweep 0 (fun i => e i.castSucc) s) := .inl rfl
        have he : e (Fin.last 0) = e ⟨0, h⟩ := rfl
        rw [sweep, step, ite_eq_left hf, update_self, e0, AiryFdd.seqTasepAt, hx', he]
        cases e ⟨0, h⟩ <;> simp [add_assoc]
      | succ k =>
        have hp := ih _ (fun i => e i.castSucc) s (fun i => hx i.castSucc) k k.lt_succ_self
        rw [← at_castSucc x e k k.lt_succ_self] at hp
        have he : e (Fin.last (k + 1)) = e ⟨k + 1, h⟩ := rfl
        have hf : Free (k + 1) (sweep (k + 1) (fun i => e i.castSucc) s) ↔
            x ⟨k + 1, h⟩ + 1 < AiryFdd.seqTasepAt x e k (by omega) := by
          rw [hp, hx', hy, Free, e0]
          simp only [Nat.add_one_ne_zero, false_or, Nat.add_sub_cancel]
          omega
        rw [sweep, step, AiryFdd.seqTasepAt, he]
        by_cases h1 : Free (k + 1) (sweep (k + 1) (fun i => e i.castSucc) s)
        · rw [ite_eq_left h1, update_self, e0]
          cases h2 : e ⟨k + 1, h⟩
          · simp [hx']
          · rw [ite_eq_left ⟨rfl, hf.1 h1⟩, hx']
            simp [add_assoc]
        · rw [ite_eq_right h1, ite_eq_right fun h3 => h1 (hf.2 h3.2), hx', e0]

private lemma sweeps_eq {y : ℕ → ℤ} (hy : ∀ k, y (k + 1) = y k - 2) (m N : ℕ) :
    ∀ (c : Fin N → Fin m → Bool) (i : Fin m),
      AiryFdd.runSeqTasep (fun i : Fin m => y i) c i = y i + (sweeps m N c start i).1 := by
  induction N with
  | zero => intro c i; simp [AiryFdd.runSeqTasep, sweeps, start]
  | succ N ih =>
    intro c i
    exact sweep_at hy m _ _ _ (ih _) i.1 i.2

/-! ### The two laws -/

/-- At least k jumps of the particle r. -/
private def atLeast (k r : ℕ) : Set St := {s | k ≤ (s r).1}

private lemma coin_law (N m : ℕ) (lo : ℤ) (j : Fin m) (k : ℕ) :
    (AiryFdd.finiteSeqLaw N fun i : Fin m => AiryFdd.flatInitial (lo + (i.1 : ℤ))).real
        {x | AiryFdd.flatInitial (lo + (j.1 : ℤ)) + k ≤ x j} =
      val (atLeast k j) (rounds m N) start := by
  classical
  have hy (q : ℕ) : AiryFdd.flatInitial (lo + ((q + 1 : ℕ) : ℤ)) =
      AiryFdd.flatInitial (lo + (q : ℤ)) - 2 := by
    simp only [AiryFdd.flatInitial]; push_cast; ring
  have hm : MeasurableSet {x : Fin m → ℤ | AiryFdd.flatInitial (lo + (j.1 : ℤ)) + k ≤ x j} :=
    measurableSet_le measurable_const (measurable_pi_apply j)
  have h := val_rounds (atLeast k j) m N [] start
  rw [List.append_nil] at h
  rw [h, measureReal_def, AiryFdd.finiteSeqLaw, sum_apply]
  simp only [_root_.smul_apply, smul_eq_mul]
  rw [ENNReal.toReal_sum (fun c _ => ENNReal.mul_ne_top (ENNReal.pow_ne_top (by simp))
      (measure_ne_top _ _)), Finset.sum_div]
  refine Finset.sum_congr rfl fun c _ => ?_
  have e := sweeps_eq (y := fun q => AiryFdd.flatInitial (lo + (q : ℤ))) hy m N c j
  rw [Measure.dirac_apply' _ hm, ENNReal.toReal_mul]
  by_cases hk : k ≤ (sweeps m N c start j).1
  · rw [indicator_of_mem (by rw [mem_ofPred_eq, e]; omega)]
    simp [val, atLeast, hk]
  · rw [indicator_of_notMem (by rw [mem_ofPred_eq, e]; omega)]
    simp [val, atLeast, hk]

/-- In a window that is long enough the front does not matter. -/
private lemma tw_eq (w : Geo.Weights) (lo : ℤ) (k : ℕ) : ∀ r, k ≤ r + 1 →
    tw (fun u => w (lo + (u.1 : ℤ), (u.2 : ℤ) + 1)) k r = Geo.flatTime w k (lo + (r : ℤ)) := by
  induction k with
  | zero => intro r _; rfl
  | succ k ih =>
    intro r hr
    rw [tw, Geo.flatTime, ih r (by omega)]
    congr 2
    rcases Nat.eq_zero_or_pos r with rfl | h0
    · obtain rfl : k = 0 := by omega
      rfl
    · rw [ite_eq_right h0.ne', ih (r - 1) (by omega), Nat.cast_sub h0]
      congr 1
      push_cast; ring

private lemma le_flatTime (w : Geo.Weights) (k : ℕ) (i : ℤ) : k ≤ Geo.flatTime w k i := by
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih => rw [Geo.flatTime]; omega

end JumpTime

open JumpTime

/-- **The law of one jump time.** -/
public theorem jumpTimeCdf : JumpTimeCdf := by
  intro T _ μ _ w hw N k i
  have hi : i ∈ ({i} : Finset ℤ) := Finset.mem_singleton_self i
  set lo := AiryFdd.flatWindowFront N {i} with hlo
  set m := AiryFdd.flatWindowSize N {i} with hm
  have h1 : lo + (AiryFdd.tasepFrontMargin N : ℤ) ≤ i := AiryFdd.flatWindowFront_le N _ ⟨i, hi⟩
  have h2 : i < lo + (m : ℤ) := AiryFdd.flatWindowSize_gt N _ ⟨i, hi⟩
  obtain ⟨r, hr⟩ : ∃ r : ℕ, i = lo + (r : ℤ) := ⟨(i - lo).toNat, by omega⟩
  have hrm : r < m := by omega
  have hN : N ≤ r + 1 := by
    have : N ≤ AiryFdd.tasepFrontMargin N + 1 := by
      rcases N with _ | N
      · omega
      · have : (N + 1) * 2 ≤ (N + 1) * (N + 1 + 1) := by gcongr; omega
        have := (Nat.le_div_iff_mul_le two_pos).2 this
        exact this.trans (Nat.le_succ _)
    omega
  -- the side of the coins
  have left : (AiryFdd.flatPosLaw N {i}).real {x | AiryFdd.flatInitial i + k ≤ x ⟨i, hi⟩} =
      val (atLeast k r) (rounds m N) start := by
    rw [← coin_law N m lo ⟨r, hrm⟩ k, AiryFdd.flatPosLaw, measureReal_def, measureReal_def,
      Measure.map_apply (f := AiryFdd.localPosMap _ _ _ _)
        (measurable_pi_iff.2 fun _ => measurable_pi_apply _)
        (measurableSet_le measurable_const (measurable_pi_apply _))]
    have hj : (⟨(i - lo).toNat, by omega⟩ : Fin m) = ⟨r, hrm⟩ := Fin.ext (by simp; omega)
    congr 2
    ext x
    change _ ≤ x ⟨(i - lo).toNat, _⟩ ↔ _ ≤ x ⟨r, hrm⟩
    rw [hj, show lo + (((⟨r, hrm⟩ : Fin m) : ℕ) : ℤ) = i from hr.symm]
  -- the side of the weights
  let W : T → ℕ × ℕ → ℕ := fun τ u => w τ (lo + (u.1 : ℤ), (u.2 : ℤ) + 1)
  have hinj : Injective fun u : ℕ × ℕ => (lo + (u.1 : ℤ), (u.2 : ℤ) + 1) := by
    rintro ⟨a, b⟩ ⟨c, d⟩ h
    simp only [Prod.mk.injEq] at h ⊢
    omega
  have right := run_law (μ := μ) (W := W) (fun u => hw.law _) (hw.independent.precomp hinj)
    (fun u => (measurable_pi_apply _).comp hw.measurable) (atLeast k r) (rounds m N) start
    (fun _ => univ) (by simp) (fun q => ⟨by ext; simp [start], fun _ _ => rfl⟩)
  have hu : con W (fun _ => univ) = univ := by ext; simp [con]
  rw [hu, univ_inter, probReal_univ, one_mul] at right
  rw [left, ← right]
  congr 1
  ext τ
  change k ≤ _ ↔ _
  rw [(good_rounds (W τ) m N r hrm).1 k, mem_ofPred_eq, hr]
  by_cases hk : k ≤ r + 1
  · rw [tw_eq (w τ) lo k r hk]
  · have a1 : k ≤ tw (W τ) k r := (tw_lt (W τ) r).le_apply
    have a2 := le_flatTime (w τ) k (lo + (r : ℤ))
    constructor <;> intro h <;> omega

end TetrominoDeposition.Goe
