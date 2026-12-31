/-
Le Chen. The edge chord, module 10 (paired flat winners), part 4: the chain. From the outputs
a < b follow the chosen flat winners backwards, one window per step, with the tie rule of the
current coin; the state (a, b, D) keeps the two sites and the accumulated reward difference,
and it freezes once b − a ≤ A r (the stopping time is built into the state). One step of the
chain is an independent window and one fair coin: `chain_step` replaces the conditional
expectations of the book.
-/
module

public import TetrominoDeposition.Cell.Edge.PairedSym

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace TetrominoDeposition.Cell.Edge

open Graphical
open Chord

/-! ### The state and one step -/

section Step

/-- The state of the paired chain: the two sites and the accumulated reward difference. -/
abbrev PState := ℤ × ℤ × ℝ

/-- The active move on a window G with the tie rule c. -/
def pmove (r : Time) (c : Bool) (G : Film) (s : PState) : PState :=
  (tsel c r G s.1, tsel c r G s.2.1, s.2.2 + fr r G s.2.1 - fr r G s.1)

/-- The stopped region b − a ≤ A r. -/
def frozen (r : Time) (A : ℝ) : Set PState := {s | (((s.2.1 - s.1 : ℤ) : ℝ) ≤ A * r)}

open Classical in
/-- One step on a window G with the tie rule c: stopped once b − a ≤ A r. -/
def pstep (r : Time) (A : ℝ) (c : Bool) (G : Film) (s : PState) : PState :=
  if s ∈ frozen r A then s else pmove r c G s

lemma tsel_meas₂ (c : Bool) (l : Time) : Measurable fun q : Film × ℤ => tsel c l q.1 q.2 :=
  measurable_from_prod_countable_left fun z => tsel_meas c l z

lemma fr_meas₂ (l : Time) : Measurable fun q : Film × ℤ => fr l q.1 q.2 :=
  measurable_from_prod_countable_left fun z => fr_meas l z

lemma frozen_meas (r : Time) (A : ℝ) : MeasurableSet (frozen r A) := by
  have hd : Measurable fun s : PState => (((s.2.1 - s.1 : ℤ) : ℝ)) :=
    (measurable_of_countable fun z : ℤ × ℤ => (((z.2 - z.1 : ℤ) : ℝ))).comp
      (measurable_fst.prodMk measurable_snd.fst)
  exact measurableSet_le hd measurable_const

lemma pmove_meas (r : Time) (c : Bool) :
    Measurable fun p : Film × PState => pmove r c p.1 p.2 := by
  have ha : Measurable ((fun q : Film × ℤ => tsel c r q.1 q.2) ∘
      fun p : Film × PState => (p.1, p.2.1)) :=
    (tsel_meas₂ c r).comp (measurable_fst.prodMk measurable_snd.fst)
  have hb : Measurable ((fun q : Film × ℤ => tsel c r q.1 q.2) ∘
      fun p : Film × PState => (p.1, p.2.2.1)) :=
    (tsel_meas₂ c r).comp (measurable_fst.prodMk measurable_snd.snd.fst)
  have fa : Measurable ((fun q : Film × ℤ => fr r q.1 q.2) ∘
      fun p : Film × PState => (p.1, p.2.1)) :=
    (fr_meas₂ r).comp (measurable_fst.prodMk measurable_snd.fst)
  have fb : Measurable ((fun q : Film × ℤ => fr r q.1 q.2) ∘
      fun p : Film × PState => (p.1, p.2.2.1)) :=
    (fr_meas₂ r).comp (measurable_fst.prodMk measurable_snd.snd.fst)
  simp only [Function.comp_def] at ha hb fa fb
  have hy := (measurable_snd.snd.snd.add fb).sub fa
  unfold pmove
  exact ha.prodMk (hb.prodMk hy)

lemma pstep_meas (r : Time) (A : ℝ) (c : Bool) :
    Measurable fun p : Film × PState => pstep r A c p.1 p.2 := by
  classical
  have hs : MeasurableSet {p : Film × PState | p.2 ∈ frozen r A} :=
    measurable_snd (frozen_meas r A)
  exact Measurable.ite hs measurable_snd (pmove_meas r c)

/-- The chain on the windows W 0, W 1, … with the coin word c, from the state s₀. -/
def pchain (r : Time) (A : ℝ) (s₀ : PState) (W : ℕ → Film) (c : ℕ → Bool) : ℕ → PState
  | 0 => s₀
  | j + 1 => pstep r A (c j) (W j) (pchain r A s₀ W c j)

lemma pchain_succ (r : Time) (A : ℝ) (s₀ : PState) (W : ℕ → Film) (c : ℕ → Bool) (j : ℕ) :
    pchain r A s₀ W c (j + 1) = pstep r A (c j) (W j) (pchain r A s₀ W c j) := rfl

/-- The state after j steps reads only the coins before j. -/
lemma pchain_coins (r : Time) (A : ℝ) (s₀ : PState) (W : ℕ → Film) {c c' : ℕ → Bool} :
    ∀ {j : ℕ}, (∀ i, i < j → c i = c' i) → pchain r A s₀ W c j = pchain r A s₀ W c' j
  | 0, _ => rfl
  | j + 1, h => by
    rw [pchain_succ, pchain_succ, h j (Nat.lt_succ_self j),
      pchain_coins r A s₀ W fun i hi => h i (Nat.lt_succ_of_lt hi)]

/-- The state after j steps reads only the windows before j. -/
lemma pchain_wins (r : Time) (A : ℝ) (s₀ : PState) {W W' : ℕ → Film} (c : ℕ → Bool) :
    ∀ {j : ℕ}, (∀ i, i < j → W i = W' i) → pchain r A s₀ W c j = pchain r A s₀ W' c j
  | 0, _ => rfl
  | j + 1, h => by
    rw [pchain_succ, pchain_succ, h j (Nat.lt_succ_self j),
      pchain_wins r A s₀ c fun i hi => h i (Nat.lt_succ_of_lt hi)]

end Step

/-! ### The fair coin as an average over words -/

section Coin

/-- A finite coin word, extended by false. -/
def cext {N : ℕ} (w : Fin N → Bool) : ℕ → Bool := fun j => if h : j < N then w ⟨j, h⟩ else false

/-- The fair coin over the first N steps: the average over the 2^N coin words. -/
def coinAvg (N : ℕ) (X : (ℕ → Bool) → ℝ) : ℝ := (∑ w : Fin N → Bool, X (cext w)) / 2 ^ N

/-- Toggle one coordinate of a word. -/
def toggle {N : ℕ} (j : Fin N) (c : Fin N → Bool) : Fin N → Bool := Function.update c j (!c j)

lemma toggle_toggle {N : ℕ} (j : Fin N) (c : Fin N → Bool) : toggle j (toggle j c) = c := by
  funext i
  by_cases hi : i = j
  · subst hi; simp [toggle]
  · simp [toggle, hi]

/-- A fair coin at coordinate j, averaged deterministically over coin words. -/
lemma sum_toggle {N : ℕ} (h : (Fin N → Bool) → ℝ) (j : Fin N) :
    ∑ c, h c = ∑ c, (h (Function.update c j true) + h (Function.update c j false)) / 2 := by
  let e : (Fin N → Bool) ≃ (Fin N → Bool) :=
    ⟨toggle j, toggle j, toggle_toggle j, toggle_toggle j⟩
  have hpt : ∀ c, h (Function.update c j true) + h (Function.update c j false) =
      h c + h (toggle j c) := by
    intro c
    cases hc : c j
    · have h1 : Function.update c j false = c := by
        rw [← hc]; exact Function.update_eq_self j c
      simp [toggle, hc, h1, add_comm]
    · have h1 : Function.update c j true = c := by
        rw [← hc]; exact Function.update_eq_self j c
      simp [toggle, hc, h1]
  simp only [hpt]
  have hd : ∀ c, (h c + h (toggle j c)) / 2 = h c / 2 + h (toggle j c) / 2 :=
    fun c => add_div _ _ _
  simp only [hd, Finset.sum_add_distrib]
  have h2 : ∑ c, h (toggle j c) / 2 = ∑ c, h c / 2 := e.sum_comp (fun c => h c / 2)
  rw [h2, ← two_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun c _ => by ring

lemma cext_update_self {N : ℕ} (w : Fin N → Bool) (j : Fin N) (v : Bool) :
    cext (Function.update w j v) j = v := by
  simp [cext, j.isLt]

lemma cext_update_ne {N : ℕ} (w : Fin N → Bool) (j : Fin N) (v : Bool) {i : ℕ} (hi : i ≠ j) :
    cext (Function.update w j v) i = cext w i := by
  unfold cext
  split_ifs with h
  · have : (⟨i, h⟩ : Fin N) ≠ j := fun e => hi (congrArg Fin.val e)
    simp [Function.update_of_ne this]
  · rfl

/-- The coin of step j is a fair coin, independent of the other coins: for a quantity that
reads the coins other than j only through H, the coin j averages out to ½ Σ_b. -/
theorem coin_fair {N j : ℕ} (hj : j < N) (H : (ℕ → Bool) → Bool → ℝ)
    (hH : ∀ c c' : ℕ → Bool, (∀ i, i ≠ j → c i = c' i) → H c = H c') :
    coinAvg N (fun c => H c (c j)) = coinAvg N (fun c => (H c true + H c false) / 2) := by
  unfold coinAvg
  congr 1
  rw [sum_toggle (fun w => H (cext w) (cext w j)) ⟨j, hj⟩]
  refine Finset.sum_congr rfl fun w _ => ?_
  have e : ∀ v, H (cext (Function.update w ⟨j, hj⟩ v)) = H (cext w) := fun v =>
    hH _ _ fun i hi => cext_update_ne w ⟨j, hj⟩ v hi
  rw [cext_update_self w ⟨j, hj⟩ true, cext_update_self w ⟨j, hj⟩ false, e, e]

end Coin

/-! ### One step: an independent window -/

section Indep

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ν : Measure Film} [IsProbabilityMeasure ν] {W : ℕ → Ω → Film}

/-- The sigma algebra of the windows before j. -/
abbrev pastSig (W : ℕ → Ω → Film) (j : ℕ) : MeasurableSpace Ω :=
  ⨆ i ∈ {i : ℕ | i < j}, MeasurableSpace.comap (W i) inferInstance

omit [MeasurableSpace Ω] in
lemma pastSig_mono (W : ℕ → Ω → Film) (j : ℕ) : pastSig W j ≤ pastSig W (j + 1) :=
  iSup₂_le fun i hi => le_iSup₂ (f := fun i (_ : i ∈ {i : ℕ | i < j + 1}) =>
    MeasurableSpace.comap (W i) inferInstance) i (Nat.lt_succ_of_lt hi)

lemma pastSig_le (hm : ∀ i, Measurable (W i)) (j : ℕ) :
    pastSig W j ≤ (inferInstance : MeasurableSpace Ω) :=
  iSup₂_le fun i _ => (hm i).comap_le

omit [MeasurableSpace Ω] in
/-- The state after j steps is a function of the windows before j. -/
lemma pchain_past (r : Time) (A : ℝ) (s₀ : PState) (c : ℕ → Bool) :
    ∀ j : ℕ, Measurable[pastSig W j] fun ω => pchain r A s₀ (fun i => W i ω) c j
  | 0 => measurable_const
  | j + 1 => by
    have hw : Measurable[pastSig W (j + 1)] (W j) :=
      (comap_measurable (W j)).mono (le_iSup₂ (f := fun i (_ : i ∈ {i : ℕ | i < j + 1}) =>
        MeasurableSpace.comap (W i) inferInstance) j (Nat.lt_succ_self j)) le_rfl
    have hs := (pchain_past r A s₀ c j).mono (pastSig_mono W j) le_rfl
    exact (pstep_meas r A (c j)).comp (hw.prodMk hs)

lemma pchain_meas (hm : ∀ i, Measurable (W i)) (r : Time) (A : ℝ) (s₀ : PState) (c : ℕ → Bool)
    (j : ℕ) : Measurable fun ω => pchain r A s₀ (fun i => W i ω) c j :=
  (pchain_past r A s₀ c j).mono (pastSig_le hm j) le_rfl

omit [IsProbabilityMeasure μ] in
/-- The state after j steps is independent of the window j. -/
lemma pchain_indep (hW : iIndepFun W μ) (hm : ∀ i, Measurable (W i)) (r : Time) (A : ℝ)
    (s₀ : PState) (c : ℕ → Bool) (j : ℕ) :
    IndepFun (fun ω => pchain r A s₀ (fun i => W i ω) c j) (W j) μ := by
  have hI : iIndep (fun i => MeasurableSpace.comap (W i) inferInstance) μ :=
    (iIndepFun_iff_iIndep _ _ _).1 hW
  have hd : Disjoint {i : ℕ | i < j} {j} := by
    refine Set.disjoint_left.2 fun i hi hj => ?_
    rw [Set.mem_singleton_iff] at hj
    rw [hj] at hi
    exact lt_irrefl _ (show j < j from hi)
  have hInd := indep_iSup_of_disjoint (fun i => (hm i).comap_le) hI hd
  rw [IndepFun_iff_Indep]
  refine indep_of_indep_of_le_right (indep_of_indep_of_le_left hInd
    (pchain_past r A s₀ c j).comap_le) ?_
  exact le_iSup₂ (f := fun i (_ : i ∈ ({j} : Set ℕ)) =>
    MeasurableSpace.comap (W i) inferInstance) j rfl

/-- One step at a fixed coin word: the window j is independent of the state and has law ν. -/
theorem step_indep (hW : iIndepFun W μ) (hm : ∀ i, Measurable (W i))
    (hlaw : ∀ i, μ.map (W i) = ν) (r : Time) (A : ℝ) (s₀ : PState) (c : ℕ → Bool) (j : ℕ)
    {g : PState → Film → ℝ}
    (hg : Integrable (fun p : PState × Film => g p.1 p.2)
      ((μ.map fun ω => pchain r A s₀ (fun i => W i ω) c j).prod ν)) :
    ∫ ω, g (pchain r A s₀ (fun i => W i ω) c j) (W j ω) ∂μ =
      ∫ ω, ∫ G, g (pchain r A s₀ (fun i => W i ω) c j) G ∂ν ∂μ := by
  set S := fun ω => pchain r A s₀ (fun i => W i ω) c j
  have hS : Measurable S := pchain_meas hm r A s₀ c j
  have hmap : μ.map (fun ω => (S ω, W j ω)) = (μ.map S).prod ν := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map hS.aemeasurable (hm j).aemeasurable).1
      (pchain_indep hW hm r A s₀ c j), hlaw j]
  have hg' : AEStronglyMeasurable (fun p : PState × Film => g p.1 p.2)
      (μ.map fun ω => (S ω, W j ω)) := by
    rw [hmap]; exact hg.aestronglyMeasurable
  calc ∫ ω, g (S ω) (W j ω) ∂μ
      = ∫ p, g p.1 p.2 ∂(μ.map fun ω => (S ω, W j ω)) :=
        (integral_map (hS.prodMk (hm j)).aemeasurable hg').symm
    _ = ∫ p, g p.1 p.2 ∂((μ.map S).prod ν) := by rw [hmap]
    _ = ∫ s, ∫ G, g s G ∂ν ∂(μ.map S) := integral_prod _ hg
    _ = ∫ ω, ∫ G, g (S ω) G ∂ν ∂μ :=
        integral_map hS.aemeasurable hg.integral_prod_left.aestronglyMeasurable

/-- One step of the chain with the fair coin (replaces E_j of book): averaged over the coin words,
the window j and the coin j may be integrated out first, the window against ν and the coin as
½ Σ_b. -/
theorem chain_step (hW : iIndepFun W μ) (hm : ∀ i, Measurable (W i))
    (hlaw : ∀ i, μ.map (W i) = ν) (r : Time) (A : ℝ) (s₀ : PState) {N j : ℕ} (hj : j < N)
    {g : PState → Film → Bool → ℝ}
    (hg : ∀ (c : ℕ → Bool) (b : Bool), Integrable (fun p : PState × Film => g p.1 p.2 b)
      ((μ.map fun ω => pchain r A s₀ (fun i => W i ω) c j).prod ν)) :
    coinAvg N (fun c => ∫ ω, g (pchain r A s₀ (fun i => W i ω) c j) (W j ω) (c j) ∂μ) =
      coinAvg N (fun c => ∫ ω, (∑ b : Bool,
        ∫ G, g (pchain r A s₀ (fun i => W i ω) c j) G b ∂ν) / 2 ∂μ) := by
  set H : (ℕ → Bool) → Bool → ℝ := fun c b =>
    ∫ ω, ∫ G, g (pchain r A s₀ (fun i => W i ω) c j) G b ∂ν ∂μ
  have h1 : (fun c => ∫ ω, g (pchain r A s₀ (fun i => W i ω) c j) (W j ω) (c j) ∂μ) =
      fun c => H c (c j) :=
    funext fun c => step_indep hW hm hlaw r A s₀ c j (g := fun s G => g s G (c j)) (hg c (c j))
  have hH : ∀ c c' : ℕ → Bool, (∀ i, i ≠ j → c i = c' i) → H c = H c' := by
    intro c c' h
    have e : ∀ ω, pchain r A s₀ (fun i => W i ω) c j = pchain r A s₀ (fun i => W i ω) c' j :=
      fun ω => pchain_coins r A s₀ _ fun i hi => h i (Nat.ne_of_lt hi)
    funext b
    simp only [H, e]
  rw [h1, coin_fair hj H hH]
  congr 1
  funext c
  have hi : ∀ b, Integrable (fun ω => ∫ G, g (pchain r A s₀ (fun i => W i ω) c j) G b ∂ν) μ := by
    intro b
    have h := (hg c b).integral_prod_left
    exact (integrable_map_measure h.aestronglyMeasurable
      (pchain_meas hm r A s₀ c j).aemeasurable).1 h
  simp only [H, Fintype.sum_bool]
  rw [integral_div, integral_add (hi true) (hi false)]

end Indep

end TetrominoDeposition.Cell.Edge
