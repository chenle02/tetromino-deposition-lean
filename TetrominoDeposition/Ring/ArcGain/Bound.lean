/-
Le Chen.
-/
module

public import TetrominoDeposition.Ring.ArcGain.Top
public import TetrominoDeposition.Ring.ExteriorModel.Target
public import TetrominoDeposition.Cell.ClockMean
public import TetrominoDeposition.Cell.SizeBias
public import TetrominoDeposition.Ring.CountLaw

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Function
open scoped NNReal ENNReal

namespace TetrominoDeposition.Ring

open Graphical Lift TwoChances ExteriorModel

namespace ArcGain

/-! ### `top` against the win events and the word length -/

lemma walk_reward {M : ℕ} : ∀ (w : List (Letter M)) (x : ℤ) (zs : List ℤ) (y q : ℤ),
    Walk w x zs y q → q ≤ 4 * w.length
  | [], _, _, _, _, h => by obtain ⟨-, -, rfl⟩ := h; simp
  | a :: w, _, _, _, q, h => by
    obtain ⟨z, r, v, -, he, hw⟩ := h
    have h₁ := walk_reward w z v _ (q - r) hw
    have h₂ := he.reward
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
    omega

lemma walk_stay {M : ℕ} : ∀ (w : List (Letter M)) (x : ℤ),
    ∃ (v : List ℤ) (y q : ℤ), Walk w x v y q ∧ 0 ≤ q
  | [], x => ⟨[], x, 0, ⟨rfl, rfl, rfl⟩, le_rfl⟩
  | a :: w, x => by
    obtain ⟨r, hr, hr0⟩ := stay_edge a x
    obtain ⟨v, y, q, hw, hq⟩ := walk_stay w x
    exact ⟨x :: v, y, q + r, ⟨x, r, v, rfl, hr, by rwa [add_sub_cancel_right]⟩, by omega⟩

variable {L : ℕ} [NeZero L]

lemma top_le_iff (f g : Surface (2*L)) (u : List (Letter (2*L))) (s : ℝ) :
    top f g u ≤ s ↔ ¬ wins none f g s u := by
  obtain ⟨hm, hb⟩ := top_isGreatest f g u
  rw [not_wins_iff]
  exact ⟨fun h _ hv => (hb hv).trans h, fun h => h hm⟩

lemma lt_top_iff (f g : Surface (2*L)) (u : List (Letter (2*L))) (s : ℝ) :
    s < top f g u ↔ wins none f g s u := by
  rw [← not_le, top_le_iff, not_not]

lemma top_le_length (f g : Surface (2*L)) (u : List (Letter (2*L)))
    (hf : ∀ z, f z ≤ 0) (hg : ∀ z, g z ≤ 0) : top f g u ≤ 4 * (u.length : ℝ) := by
  obtain ⟨-, x, p, hp, he⟩ := top_eq_max f g u
  have hq := walk_reward _ _ _ _ _ hp
  rw [List.length_reverse] at hq
  have hq' : (p.2.2 : ℝ) ≤ 4 * (u.length : ℝ) := by exact_mod_cast hq
  rw [he]
  linarith [hf x, hg p.2.1]

lemma neg_le_top (f g : Surface (2*L)) (u : List (Letter (2*L))) (Pr : ℝ)
    (hf : ∀ z, -Pr ≤ f z) (hg : ∀ z, -Pr ≤ g z) : -(2 * Pr) ≤ top f g u := by
  obtain ⟨v, y, q, hw, hq⟩ := walk_stay u.reverse 0
  have h := (top_eq_max f g u).1 0 (v, y, q) hw
  have hq' : (0 : ℝ) ≤ q := by exact_mod_cast hq
  have := hf ((0 : ℤ) : ZMod (2*L))
  have := hg ((y : ℤ) : ZMod (2*L))
  simp only at h
  linarith

/-! ### Lengths of the paired words -/

lemma emit_length {M : ℕ} [NeZero M] (A : Set (ZMod M)) (z : Slot M) :
    (emit A z).length ≤ 2 := by
  unfold emit; split_ifs <;> simp

lemma fixedGroup_length {M : ℕ} (d : Background M) : (fixedGroup d).length ≤ 2 := by
  unfold fixedGroup; split_ifs <;> simp

lemma fill_length {M : ℕ} [NeZero M] (A : Set (ZMod M)) :
    ∀ (p : Program M) (z : ℕ → Slot M), (∀ w, some w ∈ p → w.length ≤ 2) →
      (fill A p z).length ≤ 2 * p.length
  | [], _, _ => by simp [fill]
  | some w :: ps, z, h => by
    have h₁ := h w (by simp)
    have h₂ := fill_length A ps z (fun w' hw' => h w' (List.mem_cons_of_mem _ hw'))
    simp only [fill, List.length_append, List.length_cons]
    omega
  | none :: ps, z, h => by
    have h₁ := emit_length A (z 0)
    have h₂ := fill_length A ps (fun k => z (k+1))
      (fun w' hw' => h w' (List.mem_cons_of_mem _ hw'))
    simp only [fill, List.length_append, List.length_cons]
    omega

lemma program_some {M : ℕ} (K : Time → ℕ) (T : Time) :
    ∀ (j : ℕ) (D : List (Background M)) (w : List (Letter M)),
      some w ∈ program K T j D → w.length ≤ 2
  | j, [], w, h => by simp [program] at h
  | j, d :: D, w, h => by
    simp only [program, List.mem_append, List.mem_replicate, List.mem_cons] at h
    rcases h with ⟨-, h⟩ | h | h
    · cases h
    · cases h; exact fixedGroup_length d
    · exact program_some K T _ D w h

lemma program_length {M : ℕ} (K : Time → ℕ) (T : Time) :
    ∀ (j : ℕ) (D : List (Background M)), (∀ d ∈ D, K d.1 ≤ K T) →
      (program K T j D).length ≤ D.length * (K T + 1) + K T
  | j, [], _ => by simp [program]
  | j, d :: D, h => by
    have h₁ := h d (by simp)
    have h₂ := program_length K T (K d.1) D (fun e he => h e (List.mem_cons_of_mem _ he))
    simp only [program, List.length_append, List.length_replicate, List.length_cons]
    have : K d.1 - j ≤ K T := (Nat.sub_le _ _).trans h₁
    nlinarith

lemma total_mono {M : ℕ} [NeZero M] {n : Counts} (hn : ∀ i, Monotone (n i)) :
    Monotone (total (sites M n)) :=
  fun _ _ h => Finset.sum_le_sum fun _ _ => hn _ h

lemma paired_length (D : List (Background (2*L))) (T : Time) {n : Counts}
    (hn : ∀ i, Monotone (n i)) (b : Cell.Bits) (u : JarRows (2*L)) :
    (paired D T n b u).length ≤ 2 * ((D.length + 1) * (total (sites (2*L) n) T + 1)) := by
  classical
  let K := total (sites (2*L) n)
  let D' := D.filter fun d => decide (d.1 ≤ T)
  have hK : ∀ d ∈ D', K d.1 ≤ K T := by
    intro d hd
    have := (List.mem_filter.mp hd).2
    exact total_mono hn (of_decide_eq_true this)
  have h₁ := fill_length (arcs L) (program K T 0 D') (choices n b u)
    (fun w hw => program_some K T 0 D' w hw)
  have h₂ := program_length K T 0 D' hK
  have h₃ : D'.length ≤ D.length := List.length_filter_le _ _
  have h₄ : (paired D T n b u).length = (fill (arcs L) (program K T 0 D') (choices n b u)).length :=
    rfl
  rw [h₄]
  nlinarith

lemma launches_length (r : Time) (n : Counts) (k : Cell.Bits) :
    (launches L r n k).length ≤ total (sites L n) r := by
  unfold launches
  rw [List.length_map]
  exact (List.length_filter_le _ _).trans (List.length_range).le

/-! ### Integrability -/

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {α : unitInterval} {N : Ω → Counts} {K : Ω → Cell.Bits}

omit [NeZero L] [IsProbabilityMeasure P] in
lemma count_integrable (hm : MarkedClocks α P N K) (z : ℤ) (t : Time) :
    Integrable (fun ω => (N ω z t : ℝ)) P := by
  have hc := (Cell.cell_inputs hm).1
  have m : Measurable (fun ω => N ω z t) := hc.1.eval.eval
  refine ⟨((measurable_of_countable (Nat.cast : ℕ → ℝ)).comp m).aestronglyMeasurable, ?_⟩
  unfold HasFiniteIntegral
  have e : (fun ω => ‖(N ω z t : ℝ)‖ₑ) = fun ω => ((N ω z t : ℕ) : ℝ≥0∞) := by
    funext ω; simp
  rw [e, ← lintegral_map (measurable_of_countable _) m, Cell.total_law hc z t]
  have hs := Cell.size_shift t (fun _ => 1)
  simp only [mul_one, lintegral_const, measure_univ] at hs
  rw [hs]
  exact ENNReal.coe_lt_top

omit [NeZero L] [IsProbabilityMeasure P] in
lemma total_integrable (hm : MarkedClocks α P N K) (M : ℕ) [NeZero M] (t : Time) :
    Integrable (fun ω => (total (sites M (N ω)) t : ℝ)) P := by
  unfold total sites
  push_cast
  exact integrable_finsetSum _ fun i _ => count_integrable hm _ t

/-- A real function whose superlevel sets are null-measurable is a.e. strongly measurable. -/
lemma aestronglyMeasurable_of_lt {β : Type*} [MeasurableSpace β] {μ : Measure β} {F : β → ℝ}
    (h : ∀ s : ℝ, NullMeasurableSet {x | s < F x} μ) : AEStronglyMeasurable F μ := by
  have hF : NullMeasurable F μ := measurable_of_Ioi fun s => h s
  exact hF.aemeasurable.aestronglyMeasurable

/-- `top` of the paired word on two copies is integrable on the product. -/
lemma top_integrable (hm : MarkedClocks α P N K) (r : Time) (e : Bool)
    (f g : Surface (2*L)) (Pr : ℝ) (hf : ∀ z, f z ∈ Icc (-Pr) 0) (hg : ∀ z, g z ∈ Icc (-Pr) 0)
    (hnull : ∀ s : ℝ, NullMeasurableSet {q : Ω × Ω | wins none f g s
      (paired (launches L r (N q.1) (K q.1)) r (N q.2) (bitsOf e) (rowsFor (2*L) e (K q.2)))}
      (P.prod P)) :
    Integrable (fun q : Ω × Ω => top f g
      (paired (launches L r (N q.1) (K q.1)) r (N q.2) (bitsOf e) (rowsFor (2*L) e (K q.2))))
      (P.prod P) := by
  set F := fun q : Ω × Ω => top f g
      (paired (launches L r (N q.1) (K q.1)) r (N q.2) (bitsOf e) (rowsFor (2*L) e (K q.2)))
  have hmeas : AEStronglyMeasurable F (P.prod P) :=
    aestronglyMeasurable_of_lt fun s => by
      simpa only [F, lt_top_iff] using hnull s
  let X₁ := fun ω => (total (sites L (N ω)) r : ℝ)
  let X₂ := fun ω => (total (sites (2*L) (N ω)) r : ℝ)
  have hi : Integrable (fun q : Ω × Ω => 2 * Pr + 8 * ((X₁ q.1 + 1) * (X₂ q.2 + 1)))
      (P.prod P) :=
    (integrable_const _).add ((((total_integrable hm L r).add (integrable_const 1)).mul_prod
      ((total_integrable hm (2*L) r).add (integrable_const 1))).const_mul 8)
  refine hi.mono' hmeas ?_
  have hmono : ∀ᵐ q ∂(P.prod P), ∀ i, Monotone (N q.2 i) :=
    Measure.quasiMeasurePreserving_snd.ae (hm.1.2.1.mono fun ω h i => (h i).2.1)
  filter_upwards [hmono] with q hq
  have hl := paired_length (launches L r (N q.1) (K q.1)) r hq (bitsOf e) (rowsFor (2*L) e (K q.2))
  have hD := launches_length (L := L) r (N q.1) (K q.1)
  have hup := top_le_length f g (paired (launches L r (N q.1) (K q.1)) r (N q.2) (bitsOf e)
    (rowsFor (2*L) e (K q.2))) (fun z => (hf z).2) (fun z => (hg z).2)
  have hlow := neg_le_top f g (paired (launches L r (N q.1) (K q.1)) r (N q.2) (bitsOf e)
    (rowsFor (2*L) e (K q.2))) Pr (fun z => (hf z).1) (fun z => (hg z).1)
  have hPr : 0 ≤ Pr := by linarith [(hf 0).1, (hf 0).2]
  have hlen : ((paired (launches L r (N q.1) (K q.1)) r (N q.2) (bitsOf e)
      (rowsFor (2*L) e (K q.2))).length : ℝ) ≤ 2 * ((X₁ q.1 + 1) * (X₂ q.2 + 1)) := by
    have h1 : ((launches L r (N q.1) (K q.1)).length : ℝ) ≤ X₁ q.1 := by
      show ((launches L r (N q.1) (K q.1)).length : ℝ) ≤ (total (sites L (N q.1)) r : ℝ)
      exact_mod_cast hD
    have h2 : (0 : ℝ) ≤ X₂ q.2 + 1 := by positivity
    calc _ ≤ (((2 * (((launches L r (N q.1) (K q.1)).length + 1) *
          (total (sites (2*L) (N q.2)) r + 1)) : ℕ)) : ℝ) := by exact_mod_cast hl
      _ = 2 * ((((launches L r (N q.1) (K q.1)).length : ℝ) + 1) * (X₂ q.2 + 1)) := by
          push_cast; rfl
      _ ≤ 2 * ((X₁ q.1 + 1) * (X₂ q.2 + 1)) := by gcongr
  have hX : 0 ≤ (X₁ q.1 + 1) * (X₂ q.2 + 1) := by positivity
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> nlinarith

end ArcGain

end TetrominoDeposition.Ring
