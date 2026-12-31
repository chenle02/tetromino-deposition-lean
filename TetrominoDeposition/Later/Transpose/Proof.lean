/-
Le Chen. L:transpose, the one-time duality: proof of OneTimeDuality. Book, Chapter 5,
L:transpose.

A profile η of the second process and a surface h are paired by the greatest value of η + h. A step
of η and a launch on h have the same pairing. Hence the second process along the reversed word,
started from the seed, has the maximum run w 0 0. The reversed word has the law of the word. At a
Poisson time this is used at each count.
-/
module

public import TetrominoDeposition.Later.Transpose.Target
public import TetrominoDeposition.Ring.Observe
public import TetrominoDeposition.Ring.PairLaw
public import TetrominoDeposition.Ring.Blocks
public import TetrominoDeposition.Ring.Dynamics

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set

namespace TetrominoDeposition.Later.Transpose

open Graphical _root_.TetrominoDeposition.Ring

variable {L : ℕ}

/-! ### The matrix of a launch -/

/-- A finite largest value is attained. -/
lemma largest {ι : Type*} {s : Finset ι} {f : ι → WithBot ℤ} {r : ℤ} (h : s.sup f = r) :
    ∃ i ∈ s, s.sup f = f i := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · rw [Finset.sup_empty] at h
    exact absurd h WithBot.bot_ne_coe
  · exact Finset.exists_mem_eq_sup s hs f

/-- On the footprint a finite entry is the weight of a contact offset. -/
lemma entry_attained {a : Letter L} (ha : Landing.width a.2 < L) {j : ℤ}
    (hj : j ∈ footprint a.2) {z : ZMod L} {r : ℤ}
    (h : launchMatrix a (a.1 + (j : ZMod L)) z = r) :
    ∃ c ∈ readers a.2, a.1 + (c : ZMod L) = z ∧ weight a.2 j c = r := by
  rw [launchMatrix, ite_eq_left ⟨j, hj, rfl⟩] at h
  obtain ⟨p, hp, e⟩ := largest h
  obtain ⟨h1, h2, h3⟩ := Finset.mem_filter.1 hp
  obtain ⟨h4, h5⟩ := Finset.mem_product.1 h1
  have e1 : p.1 = j := Landing.ring_separate a.1 ha h4 hj h2
  refine ⟨p.2, h5, h3, ?_⟩
  rw [← e1]
  exact WithBot.coe_injective (e.symm.trans h)

/-- On the footprint every contact offset is counted. -/
lemma entry_bound (a : Letter L) {j c : ℤ} (hj : j ∈ footprint a.2) (hc : c ∈ readers a.2) :
    ∃ r : ℤ, launchMatrix a (a.1 + (j : ZMod L)) (a.1 + (c : ZMod L)) = r ∧
      weight a.2 j c ≤ r := by
  refine WithBot.coe_le_iff.1 ?_
  rw [launchMatrix, ite_eq_left ⟨j, hj, rfl⟩]
  exact Finset.le_sup (f := fun p : ℤ × ℤ => ((weight a.2 p.1 p.2 : ℤ) : WithBot ℤ))
    (b := (j, c)) (Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hj, hc⟩, rfl, rfl⟩)

/-- The matrix acts as the launch. -/
theorem matrix_acts {a : Letter L} (ha : Landing.width a.2 < L) (h : Surface L) (x : ZMod L) :
    IsGreatest {q : ℝ | ∃ (z : ZMod L) (r : ℤ), launchMatrix a x z = r ∧ q = r + h z}
      (launch h a x) := by
  by_cases hx : ∃ j ∈ footprint a.2, a.1 + (j : ZMod L) = x
  · obtain ⟨j, hj, rfl⟩ := hx
    rw [on_foot ha hj]
    obtain ⟨⟨c, hc, he⟩, ub⟩ := Cell.real_row hj fun c => h (a.1 + c)
    have upper {z : ZMod L} {r : ℤ} (hr : launchMatrix a (a.1 + (j : ZMod L)) z = r) :
        (r : ℝ) + h z ≤ Cell.realStep a.2 j fun c => h (a.1 + c) := by
      obtain ⟨d, hd, rfl, rfl⟩ := entry_attained ha hj hr
      rw [add_comm]
      exact ub (mem_image_of_mem _ hd)
    refine ⟨?_, ?_⟩
    · obtain ⟨r, hr, hw⟩ := entry_bound a hj hc
      refine ⟨a.1 + c, r, hr, le_antisymm ?_ (upper hr)⟩
      have hw : (weight a.2 j c : ℝ) ≤ r := Int.cast_le.2 hw
      dsimp only at he
      linarith
    · rintro q ⟨z, r, hr, rfl⟩
      exact upper hr
  · have entry (z : ZMod L) : launchMatrix a x z = if x = z then 0 else ⊥ := by
      rw [launchMatrix, ite_eq_right hx]
    rw [off_foot a h x fun j hj e => hx ⟨j, hj, e⟩]
    refine ⟨⟨x, 0, by rw [entry, ite_eq_left rfl]; rfl, by simp⟩, ?_⟩
    rintro q ⟨z, r, hr, rfl⟩
    rw [entry] at hr
    split_ifs at hr with hz
    · obtain rfl : (0 : ℤ) = r := WithBot.coe_injective hr
      rw [hz]
      simp
    · exact absurd hr WithBot.bot_ne_coe

/-! ### The pairing -/

/-- The finite values of η + h. -/
def pairing (η : ZMod L → WithBot ℤ) (h : Surface L) : Set ℝ :=
  {q | ∃ (x : ZMod L) (k : ℤ), η x = k ∧ q = k + h x}

variable [NeZero L]

lemma step_attained {η : ZMod L → WithBot ℤ} {a : Letter L} {z : ZMod L} {k : ℤ}
    (h : columnStep η a z = k) :
    ∃ (x : ZMod L) (i r : ℤ), η x = i ∧ launchMatrix a x z = r ∧ i + r = k := by
  obtain ⟨x, _, e⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (ZMod L))
    Finset.univ_nonempty fun x => η x + launchMatrix a x z
  obtain ⟨i, r, h1, h2, h3⟩ := WithBot.add_eq_coe.1 (e.symm.trans h)
  exact ⟨x, i, r, h1.symm, h2.symm, h3⟩

lemma step_bound {η : ZMod L → WithBot ℤ} {a : Letter L} {x z : ZMod L} {i r : ℤ}
    (h1 : η x = i) (h2 : launchMatrix a x z = r) :
    ∃ k : ℤ, columnStep η a z = k ∧ i + r ≤ k := by
  refine WithBot.coe_le_iff.1 ?_
  rw [WithBot.coe_add, ← h1, ← h2]
  exact Finset.le_sup (f := fun x => η x + launchMatrix a x z) (Finset.mem_univ x)

/-- A launch on the surface may be read as a step of the second process. -/
lemma pairing_step {η : ZMod L → WithBot ℤ} {a : Letter L} (ha : Landing.width a.2 < L)
    {h : Surface L} {q : ℝ} (hq : IsGreatest (pairing η (launch h a)) q) :
    IsGreatest (pairing (columnStep η a) h) q := by
  obtain ⟨⟨x, i, hi, rfl⟩, ub⟩ := hq
  have upper {z : ZMod L} {k : ℤ} (hk : columnStep η a z = k) :
      (k : ℝ) + h z ≤ i + launch h a x := by
    obtain ⟨y, i', r', h1, h2, rfl⟩ := step_attained hk
    have e1 := (matrix_acts ha h y).2 ⟨z, r', h2, rfl⟩
    have e2 := ub ⟨y, i', h1, rfl⟩
    push_cast
    linarith
  refine ⟨?_, ?_⟩
  · obtain ⟨z, r, hr, e⟩ := (matrix_acts ha h x).1
    obtain ⟨k, hk, hle⟩ := step_bound hi hr
    refine ⟨z, k, hk, le_antisymm ?_ (upper hk)⟩
    have hle : (i : ℝ) + r ≤ k := by exact_mod_cast hle
    linarith
  · rintro q ⟨z, k, hk, rfl⟩
    exact upper hk

/-- The second process along the reversed word, against the surface before the word. -/
lemma pairing_word {w : List (Letter L)} (hw : Fits w) (η : ZMod L → WithBot ℤ) {h : Surface L}
    {q : ℝ} (hq : IsGreatest (pairing η (run w h)) q) :
    IsGreatest (pairing (w.reverse.foldl columnStep η) h) q := by
  induction w using List.reverseRecOn generalizing η with
  | nil => exact hq
  | append_singleton w a ih =>
    rw [run_snoc] at hq
    rw [List.reverse_append, List.reverse_singleton, List.singleton_append, List.foldl_cons]
    exact ih (fits_snoc hw).1 _ (pairing_step (fits_snoc hw).2 hq)

/-- **The duality for one word**: the reversed word gives the height at the origin. -/
theorem word_duality {w : List (Letter L)} (hw : Fits w) :
    Finset.univ.sup (columns w.reverse) = (columnMax w.reverse : WithBot ℤ) ∧
      (columnMax w.reverse : ℝ) = run w 0 0 := by
  have start : IsGreatest (pairing (seed (L := L)) (run w 0)) (run w 0 0) := by
    refine ⟨⟨0, 0, by rw [seed, ite_eq_left rfl]; rfl, by simp⟩, ?_⟩
    rintro q ⟨x, k, hk, rfl⟩
    rw [seed] at hk
    split_ifs at hk with hx
    · obtain rfl : (0 : ℤ) = k := WithBot.coe_injective hk
      rw [hx]
      simp
    · exact absurd hk WithBot.bot_ne_coe
  obtain ⟨⟨x, k, hk, e⟩, ub⟩ := pairing_word hw seed start
  have top : Finset.univ.sup (columns w.reverse) = (k : WithBot ℤ) := by
    refine le_antisymm (Finset.sup_le fun y _ => WithBot.le_coe_iff.2 fun i hi => ?_) ?_
    · have := ub ⟨y, i, hi, rfl⟩
      rw [e] at this
      simpa using this
    · rw [← hk]
      exact Finset.le_sup (f := columns w.reverse) (Finset.mem_univ x)
  have m : columnMax w.reverse = k := by rw [columnMax, top]; rfl
  exact ⟨by rw [m, top], by rw [m, e]; simp⟩

/-! ### The laws -/

variable {μ : Measure Mark} [IsProbabilityMeasure μ] {S : Type*} [MeasurableSpace S]
  {P : Measure S} {Z : S → ℕ → Letter L}

/-- The word and its reversal have one law. -/
lemma reversed_law (n : ℕ) (D : Set (List (Letter L))) :
    wordLaw L μ n {u | (List.ofFn u).reverse ∈ D} = wordLaw L μ n {u | List.ofFn u ∈ D} := by
  have : IsProbabilityMeasure (letterLaw L μ) := by unfold letterLaw; infer_instance
  have ind : iIndepFun (fun (i : Fin n) (u : Fin n → Letter L) => u i) (wordLaw L μ n) :=
    iIndepFun_pi (X := fun _ => id) fun _ => aemeasurable_id
  have hr : HasLaw (fun (u : Fin n → Letter L) j => u (Fin.rev j)) (wordLaw L μ n)
      (wordLaw L μ n) := (ind.precomp Fin.rev_injective).hasLaw_pi fun j =>
        (measurePreserving_eval (fun _ : Fin n => letterLaw L μ) (Fin.rev j)).hasLaw
  have e (u : Fin n → Letter L) :
      (List.ofFn u).reverse = List.ofFn fun j => u (Fin.rev j) := by
    refine List.ext_getElem (by simp) fun i h1 h2 => ?_
    simp only [List.getElem_reverse, List.getElem_ofFn, List.length_ofFn]
    congr 1
    refine Fin.ext ?_
    simp only [Fin.val_rev]
    omega
  simp_rw [e]
  conv_rhs => rw [← hr.map_eq]
  rw [Measure.map_apply (measurable_of_countable _) (to_countable _).measurableSet]
  rfl

/-- One count: the two events have the same mass under the law of the word. -/
lemma word_law (ha : Admissible L μ) (h : IID P (letterLaw L μ) Z) (n : ℕ) (s : Set ℝ) :
    wordLaw L μ n {u | run (List.ofFn u) 0 0 ∈ s} =
      wordLaw L μ n {u | (columnMax (List.ofFn u) : ℝ) ∈ s} := by
  have fits : ∀ᵐ u ∂wordLaw L μ n, Fits (List.ofFn u) := by
    refine ((h.prefix_law n).ae_iff (p := fun u => Fits (List.ofFn u))
      (measurable_of_countable _)).1 ?_
    filter_upwards [h.fits_ae ha] with ω hω
    rw [← prefix_list]
    exact hω n
  refine Eq.trans (measure_congr ?_) (reversed_law n {w | (columnMax w : ℝ) ∈ s})
  filter_upwards [fits] with u hu
  rw [(word_duality hu).2]

lemma split_count {K : S → ℕ} (mK : Measurable K) {A : Set S} (hA : MeasurableSet A) :
    P A = ∑' n, P {ω | K ω = n ∧ ω ∈ A} := by
  have hm (n : ℕ) : MeasurableSet {ω | K ω = n ∧ ω ∈ A} :=
    (mK (measurableSet_singleton n)).inter hA
  have dis : Pairwise (Function.onFun Disjoint fun n => {ω | K ω = n ∧ ω ∈ A}) :=
    fun i j hij => Set.disjoint_left.2 fun ω (h1 : K ω = i ∧ ω ∈ A) (h2 : K ω = j ∧ ω ∈ A) =>
      hij (h1.1.symm.trans h2.1)
  rw [← measure_iUnion dis hm]
  congr 1
  ext ω
  simp

/-- A function of the word at a random count is measurable. -/
lemma count_measurable {K : S → ℕ} (mK : Measurable K) (mZ : Measurable Z)
    (F : List (Letter L) → ℝ) : Measurable fun ω => F (firstLaunches (Z ω) (K ω)) := by
  have m : Measurable fun p : ℕ × (ℕ → Letter L) => F (firstLaunches p.2 p.1) := by
    refine measurable_from_prod_countable_right fun n => ?_
    have e : (fun z : ℕ → Letter L => F (firstLaunches z n)) =
        (fun u : Fin n → Letter L => F (List.ofFn u)) ∘ fun z j => z j.val :=
      funext fun z => congrArg F (prefix_list z n)
    change Measurable fun z : ℕ → Letter L => F (firstLaunches z n)
    rw [e]
    exact (measurable_of_countable _).comp
      (measurable_pi_iff.2 fun j => measurable_pi_apply j.val)
  exact m.comp (mK.prodMk mZ)

/-- A random count whose joint masses with the word are products. -/
lemma count_duality (ha : Admissible L μ) (h : IID P (letterLaw L μ) Z) {K : S → ℕ}
    (mK : Measurable K) {c : ℕ → ENNReal}
    (hc : ∀ (n : ℕ) (D : Set (Fin n → Letter L)),
      P {ω | K ω = n ∧ (fun j : Fin n => Z ω j.val) ∈ D} = c n * wordLaw L μ n D) :
    IdentDistrib (fun ω => height (Z ω) (K ω) 0)
      (fun ω => (columnMax (firstLaunches (Z ω) (K ω)) : ℝ)) P P := by
  have m1 : Measurable fun ω => height (Z ω) (K ω) 0 :=
    count_measurable mK h.1 fun w => run w 0 0
  have m2 : Measurable fun ω => (columnMax (firstLaunches (Z ω) (K ω)) : ℝ) :=
    count_measurable mK h.1 fun w => (columnMax w : ℝ)
  refine ⟨m1.aemeasurable, m2.aemeasurable, Measure.ext fun s hs => ?_⟩
  rw [Measure.map_apply m1 hs, Measure.map_apply m2 hs, split_count mK (m1 hs),
    split_count mK (m2 hs)]
  refine tsum_congr fun n => ?_
  have e1 : {ω | K ω = n ∧ ω ∈ (fun ω => height (Z ω) (K ω) 0) ⁻¹' s} =
      {ω | K ω = n ∧ (fun j : Fin n => Z ω j.val) ∈
        {u : Fin n → Letter L | run (List.ofFn u) 0 0 ∈ s}} := by
    ext ω
    refine and_congr_right fun hn => ?_
    change run ((List.range (K ω)).map (Z ω)) 0 0 ∈ s ↔ _
    rw [hn, prefix_list]
    rfl
  have e2 : {ω | K ω = n ∧ ω ∈ (fun ω => (columnMax (firstLaunches (Z ω) (K ω)) : ℝ)) ⁻¹' s} =
      {ω | K ω = n ∧ (fun j : Fin n => Z ω j.val) ∈
        {u : Fin n → Letter L | (columnMax (List.ofFn u) : ℝ) ∈ s}} := by
    ext ω
    refine and_congr_right fun hn => ?_
    change (columnMax ((List.range (K ω)).map (Z ω)) : ℝ) ∈ s ↔ _
    rw [hn, prefix_list]
    rfl
  rw [e1, e2, hc, hc, word_law ha h]

/-- **L:transpose**, the one-time duality. -/
theorem oneTimeDuality.{u} : OneTimeDuality.{u} := by
  intro L _ μ _ ha
  refine ⟨fun a hw h x => matrix_acts hw h x, fun w hw => ?_, ?_⟩
  · have hr : Fits w.reverse := fun a h => hw a (List.mem_reverse.1 h)
    have := (word_duality hr).1
    rw [List.reverse_reverse] at this
    exact this.symm
  · intro S _ P _
    refine ⟨fun Z h n => ?_, ?_⟩
    · refine count_duality (K := fun _ => n) (c := fun k => if n = k then 1 else 0) ha h
        measurable_const fun k D => ?_
      by_cases hk : n = k
      · subst hk
        simp only [true_and, ite_true, one_mul]
        have e : wordLaw L μ n D = P ((fun ω (j : Fin n) => Z ω j.val) ⁻¹' D) := by
          rw [← Measure.map_apply_of_aemeasurable (h.prefix_law n).aemeasurable
            (to_countable D).measurableSet, (h.prefix_law n).map_eq]
        exact e.symm
      · simp [hk]
    · intro N B A _ hC K Z t
      obtain ⟨_, _, mK, _, _, hZ, _, hm⟩ := hC
      exact count_duality ha hZ ((measurable_pi_apply t).comp mK) (hm t).2.1

end TetrominoDeposition.Later.Transpose
