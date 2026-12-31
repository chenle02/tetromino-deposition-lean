/-
Le Chen. Proof of L:exit-band, second part: the heights at the time s are
independent of the clock counts and of the noise on (s,t]. Book, Chapter 12.
-/
module

public import TetrominoDeposition.Mix.CentredNoise
public import TetrominoDeposition.Mix.NoiseExists
public import Mathlib.Probability.Independence.Process.Basic
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.MeasureTheory.Function.Floor

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Mix

open Graphical (Counts Time Profile tick mesh)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- Finitely many times up to s, listed in order, with s and then t at the end. -/
lemma listed (I : Finset Time) {s t : Time} (hst : s ≤ t) :
    ∃ (τ : ℕ → Time) (k : ℕ), Monotone τ ∧ τ k = s ∧ τ (k+1) = t ∧
      ∀ u ∈ I, ∃ j ≤ k, τ j = min u s := by
  classical
  let S : Finset Time := insert s (I.image (min · s))
  have hS : ∀ u ∈ S, u ≤ s := by
    intro u hu
    rcases Finset.mem_insert.mp hu with rfl | hu
    · exact le_rfl
    · obtain ⟨v, -, rfl⟩ := Finset.mem_image.mp hu
      exact min_le_right _ _
  have hs : s ∈ S := Finset.mem_insert_self _ _
  obtain ⟨k, hk⟩ : ∃ k, S.card = k + 1 :=
    ⟨S.card - 1, by have := Finset.card_pos.mpr ⟨s, hs⟩; omega⟩
  let f := S.orderEmbOfFin hk
  let τ : ℕ → Time := fun i => if h : i < k + 1 then f ⟨i, h⟩ else t
  have hτ (i : Fin (k+1)) : τ i = f i := dite_eq_left i.2
  have hm (i : Fin (k+1)) : f i ∈ S := S.orderEmbOfFin_mem hk i
  have hr : ∀ u ∈ S, ∃ i, f i = u := fun u hu => by
    have : u ∈ Set.range f := by rw [Finset.range_orderEmbOfFin]; exact hu
    exact this
  refine ⟨τ, k, fun i j hij => ?_, ?_, by simp [τ], fun u hu => ?_⟩
  · by_cases hj : j < k + 1
    · have hi : i < k + 1 := hij.trans_lt hj
      simp only [τ, hi, hj, dite_true]
      exact f.monotone hij
    · by_cases hi : i < k + 1
      · simp only [τ, hi, hj, dite_true, dite_false]
        exact (hS _ (hm _)).trans hst
      · simp only [τ, hi, hj, dite_false, le_refl]
  · obtain ⟨i, hi⟩ := hr s hs
    have h1 : f i ≤ f (Fin.last k) := f.monotone (Fin.le_last i)
    have h2 := hτ (Fin.last k)
    rw [Fin.val_last] at h2
    rw [h2]
    exact le_antisymm (hS _ (hm _)) (hi ▸ h1)
  · obtain ⟨i, hi⟩ := hr (min u s)
      (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hu))
    exact ⟨i, Nat.le_of_lt_succ i.2, (hτ i).trans hi⟩

/-- Two independent variables as a family. -/
lemma pair_indep {β : Type*} [MeasurableSpace β] {X : Bool → Ω → β}
    (h : IndepFun (X false) (X true) P) : iIndepFun X P := by
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S sets hsets
  by_cases ht : true ∈ S <;> by_cases hf : false ∈ S
  · have : S = {false, true} := by ext b; cases b <;> simp [ht, hf]
    subst this
    rw [Finset.prod_pair Bool.false_ne_true, Finset.set_biInter_insert,
      Finset.set_biInter_singleton]
    exact h.measure_inter_preimage_eq_mul _ _ (hsets false (by simp)) (hsets true (by simp))
  · have : S = {true} := by ext b; cases b <;> simp [ht, hf]
    subst this; simp
  · have : S = {false} := by ext b; cases b <;> simp [ht, hf]
    subst this; simp
  · have : S = ∅ := by ext b; cases b <;> simp [ht, hf]
    subst this; simp

/-- For one process with independent increments. -/
lemma past_increment {V : Time → Ω → ℝ} (h : HasIndepIncrements V P) (hV : ∀ t, Measurable (V t))
    {s t : Time} (hst : s ≤ t) :
    IndepFun (fun ω u => V (min u s) ω - V 0 ω) (fun ω => V t ω - V s ω) P := by
  refine IndepFun.process_indepFun (fun u => (hV _).sub (hV _)) ((hV _).sub (hV _)) fun I => ?_
  classical
  obtain ⟨τ, k, hτ, hk, hk', hj⟩ := listed (insert 0 I) hst
  let Y : ℕ → Ω → ℝ := fun i ω => V (τ (i+1)) ω - V (τ i) ω
  have hY : ∀ i, Measurable (Y i) := fun i => (hV _).sub (hV _)
  obtain ⟨j₀, h₀, e₀⟩ := hj 0 (Finset.mem_insert_self _ _)
  choose! j hjk hje using hj
  -- the past, read from the increments
  let S : ((Finset.range k) → ℝ) → ℕ → ℝ := fun y m =>
    ∑ i : Finset.range k, if (i : ℕ) < m then y i else 0
  have hS (m : ℕ) : Measurable fun y => S y m := by
    refine Finset.measurable_fun_sum _ fun i _ => ?_
    split_ifs
    · exact measurable_pi_apply i
    · exact measurable_const
  have sum (ω : Ω) {m : ℕ} (hm : m ≤ k) : S (fun i => Y i ω) m = V (τ m) ω - V (τ 0) ω := by
    rw [← Finset.sum_range_sub (fun i => V (τ i) ω)]
    change (∑ i : Finset.range k, (fun i => if i < m then Y i ω else 0) i) = _
    rw [Finset.sum_coe_sort (Finset.range k) fun i => if i < m then Y i ω else 0,
      ← Finset.sum_filter]
    congr 1
    ext i; simp only [Finset.mem_filter, Finset.mem_range]; omega
  have h1 := ((h.nat hτ).indepFun_finset (Finset.range k) {k} (by simp) hY).comp
    (φ := fun y (u : I) => S y (j u) - S y j₀)
    (ψ := fun y => y ⟨k, Finset.mem_singleton_self k⟩)
    (Measurable.of_eval fun u => (hS _).sub (hS _))
    (show Measurable fun y : ({k} : Finset ℕ) → ℝ => y ⟨k, Finset.mem_singleton_self k⟩ by fun_prop)
  refine h1.congr (ae_of_all _ fun ω => ?_) (ae_of_all _ fun ω => ?_)
  · funext u
    have hu : (u : Time) ∈ insert 0 I := Finset.mem_insert_of_mem u.2
    change S (fun i => Y i ω) (j u) - S (fun i => Y i ω) j₀ = _
    rw [sum ω (hjk u hu), sum ω h₀, hje u hu, e₀, min_eq_left (zero_le (a := s))]
    ring
  · change V (τ (k+1)) ω - V (τ k) ω = _
    rw [hk, hk']

/-- For a family of independent processes. -/
lemma past_family {ι : Type*} [Countable ι] {V : ι → Time → Ω → ℝ}
    (hV : ∀ i t, Measurable (V i t)) (hi : iIndepFun (fun i ω t => V i t ω) P)
    (h : ∀ i, HasIndepIncrements (V i) P) {s t : Time} (hst : s ≤ t) :
    IndepFun (fun ω i u => V i (min u s) ω - V i 0 ω) (fun ω i => V i t ω - V i s ω) P := by
  classical
  let Z : ι → Bool → Ω → Time → ℝ := fun i b ω u =>
    if b then V i t ω - V i s ω else V i (min u s) ω - V i 0 ω
  have hZ (i b) : Measurable (Z i b) := Measurable.of_eval fun u => by
    cases b
    · exact (hV _ _).sub (hV _ _)
    · exact (hV _ _).sub (hV _ _)
  have two (i) : iIndepFun (Z i) P := by
    have h1 := (past_increment (h i) (hV i) hst).comp measurable_id
      (show Measurable fun (y : ℝ) (_ : Time) => y from Measurable.of_eval fun _ => measurable_id)
    have e0 : Z i false = id ∘ fun ω u => V i (min u s) ω - V i 0 ω := by
      funext ω u; simp [Z]
    have e1 : Z i true = (fun (y : ℝ) (_ : Time) => y) ∘ fun ω => V i t ω - V i s ω := by
      funext ω u; simp [Z]
    exact pair_indep (e0 ▸ e1 ▸ h1)
  have all : iIndepFun (fun (p : ι × Bool) ω => Z p.1 p.2 ω) P := by
    refine iIndepFun_uncurry' hZ ?_ two
    refine hi.comp (fun _ (v : Time → ℝ) (b : Bool) (u : Time) =>
      if b = true then v t - v s else v (min u s) - v 0) fun i => ?_
    refine Measurable.of_eval fun b => Measurable.of_eval fun u => ?_
    cases b
    · exact (measurable_pi_apply _).sub (measurable_pi_apply _)
    · exact (measurable_pi_apply _).sub (measurable_pi_apply _)
  have h2 : IndepFun (fun ω i => Z i false ω) (fun ω i => Z i true ω) P := by
    refine IndepFun.process_indepFun_process (fun i => hZ i false) (fun i => hZ i true)
      fun I J => ?_
    have h3 := all.indepFun_finset (I ×ˢ {false}) (J ×ˢ {true})
      (Finset.disjoint_left.mpr fun p h1 h2 => by
        have := (Finset.mem_product.mp h1).2; have := (Finset.mem_product.mp h2).2
        simp_all) fun p => hZ _ _
    exact h3.comp (φ := fun y (i : I) => y ⟨(i, false), by simp⟩)
      (ψ := fun y (i : J) => y ⟨(i, true), by simp⟩)
      (Measurable.of_eval fun i => measurable_pi_apply _)
      (Measurable.of_eval fun i => measurable_pi_apply _)
  have h3 := h2.comp measurable_id (show Measurable fun (y : ι → Time → ℝ) i => y i 0 from
    Measurable.of_eval fun i => (measurable_pi_apply 0).comp (measurable_pi_apply i))
  simpa [Z, Function.comp_def] using h3

variable {N : Ω → Counts} {W : Ω → Noise}

/-- Clocks and noise as one family of real processes. -/
def joint (N : Ω → Counts) (W : Ω → Noise) (p : ℤ × Bool) (t : Time) (ω : Ω) : ℝ :=
  if p.2 then (N ω p.1 t : ℝ) else W ω p.1 t

omit [IsProbabilityMeasure P] in
lemma joint_meas (h : StickyNoise P N W) (p : ℤ × Bool) (t : Time) :
    Measurable (joint N W p t) := by
  obtain ⟨i, b⟩ := p
  cases b
  · exact (measurable_pi_apply t).comp ((measurable_pi_apply i).comp h.measurable)
  · exact (measurable_from_nat (f := fun k : ℕ => (k : ℝ))).comp
      ((measurable_pi_apply t).comp ((measurable_pi_apply i).comp h.clocks.1))

omit [IsProbabilityMeasure P] in
lemma joint_increments (h : StickyNoise P N W) (p : ℤ × Bool) :
    HasIndepIncrements (joint N W p) P := by
  obtain ⟨i, b⟩ := p
  cases b
  · exact h.increments i
  · intro n τ hτ
    have h1 := (h.clocks.2.2.2.1 i n τ hτ).comp (fun _ (k : ℕ) => (k : ℝ))
      fun _ => measurable_from_nat
    refine h1.congr fun j => ?_
    filter_upwards [h.clocks.2.1] with ω hω
    exact Nat.cast_sub ((hω i).2.1 (hτ (Fin.castSucc_le_succ j)))

lemma joint_indep (h : StickyNoise P N W) : iIndepFun (fun p ω t => joint N W p t ω) P := by
  let X : Bool → ℤ → Ω → Time → ℝ := fun b i ω t => joint N W (i, b) t ω
  have hX (b i) : Measurable (X b i) := Measurable.of_eval fun t => joint_meas h (i, b) t
  have mc : Measurable fun (v : Time → ℕ) t => (v t : ℝ) :=
    Measurable.of_eval fun t => measurable_from_nat.comp (measurable_pi_apply t)
  have h1 : IndepFun (fun ω i => X false i ω) (fun ω i => X true i ω) P :=
    h.indep.symm.comp measurable_id (show Measurable fun (n : Counts) i t => (n i t : ℝ) from
      Measurable.of_eval fun i => mc.comp (measurable_pi_apply i))
  have h2 : iIndepFun (fun b ω i => X b i ω) P := pair_indep h1
  have h3 : iIndepFun (fun (p : Bool × ℤ) ω => X p.1 p.2 ω) P := by
    refine iIndepFun_uncurry' hX h2 fun b => ?_
    cases b
    · exact h.sites
    · exact h.clocks.2.2.1.comp (fun _ v t => (v t : ℝ)) fun _ => mc
  exact h3.precomp (g := fun p : ℤ × Bool => (p.2, p.1)) fun p q hpq => by
    simp only [Prod.mk.injEq] at hpq; exact Prod.ext hpq.2 hpq.1

lemma grid_congr {r : ℝ} {n n' : Counts} {w w' : Noise} {f : Profile ℝ} {d : Time} {m : ℕ}
    (hn : ∀ x, ∀ i ≤ m, n x (tick 0 d i) = n' x (tick 0 d i))
    (hw : ∀ x, ∀ i ≤ m, w' x (tick 0 d i) = w x (tick 0 d i) - w x 0) :
    ∀ i ≤ m, ∀ x, grid r n w f d i x = grid r n' w' f d i x := by
  intro i
  induction i with
  | zero => intro _ x; rfl
  | succ i ih =>
    intro hi x
    have h := ih (by omega)
    rw [grid_succ, grid_succ, h, h, h, hn x i (by omega), hn x (i+1) hi, hw x i (by omega),
      hw x (i+1) hi, sub_sub_sub_cancel_right]

/-- The heights at s, read from the past alone. -/
def pastRead (r : ℝ) (f : Profile ℝ) (s : Time) (V : ℤ × Bool → Time → ℝ) (x : ℤ) : ℝ :=
  noiseFlow r (fun i u => ⌊V (i, true) u⌋₊, fun i u => V (i, false) u, f) x s

lemma pastRead_meas (r : ℝ) (f : Profile ℝ) (s : Time) : Measurable (pastRead r f s) := by
  refine Measurable.of_eval fun x => (noiseFlow_measurable r x s).comp ?_
  have hv (p : ℤ × Bool) (u : Time) : Measurable fun V : ℤ × Bool → Time → ℝ => V p u :=
    (measurable_pi_apply u).comp (measurable_pi_apply p)
  exact (Measurable.of_eval fun i => Measurable.of_eval fun u => (Nat.measurable_floor (R := ℝ)).comp
    (hv _ _)).prodMk ((Measurable.of_eval fun i => Measurable.of_eval fun u => hv _ _).prodMk
      measurable_const)

omit [MeasurableSpace Ω] in
lemma pastRead_eq (r : ℝ) (f : Profile ℝ) (s : Time) {ω : Ω} (h0 : ∀ i, N ω i 0 = 0) :
    pastRead r f s (fun p u => joint N W p (min u s) ω - joint N W p 0 ω) =
      fun x => noiseFlow r (N ω, W ω, f) x s := by
  funext x
  have ht (m i : ℕ) (hi : i ≤ m) : tick 0 (mesh 0 s m) i ≤ s := by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · obtain rfl := Nat.le_zero.mp hi
      simp
    · exact (Graphical.tick_mono 0 _ hi).trans (Graphical.tick_end bot_le hm).le
  unfold pastRead noiseFlow
  congr 1
  funext m
  refine (grid_congr (m := m) (fun x i hi => ?_) (fun x i hi => ?_) m le_rfl x).symm
  · simp [joint, h0, min_eq_left (ht m i hi)]
  · simp [joint, min_eq_left (ht m i hi)]

/-- The heights at s are independent of the counts and the noise increments on (s,t]. -/
theorem past_future (h : StickyNoise P N W) (r : ℝ) (f : Profile ℝ) {s t : Time} (hst : s ≤ t) :
    IndepFun (fun ω x => noiseFlow r (N ω, W ω, f) x s)
      (fun ω p => joint N W p t ω - joint N W p s ω) P := by
  have h1 := (past_family (joint_meas h) (joint_indep h) (joint_increments h) hst).comp
    (pastRead_meas r f s) measurable_id
  refine h1.congr ?_ (ae_of_all _ fun _ => rfl)
  filter_upwards [h.clocks.2.1] with ω hω
  exact pastRead_eq r f s fun i => (hω i).1

end TetrominoDeposition.Mix
