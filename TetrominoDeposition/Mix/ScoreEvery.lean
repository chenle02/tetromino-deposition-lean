/-
Le Chen. An exponential bound over every path (E:power-path-exp)
and the tail over all reachable starts, with constants that do not see the fraction.
-/
module

public import TetrominoDeposition.Mix.ScorePath
public import TetrominoDeposition.Ages.ScoreSupplyRoute

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Mix

open Graphical Cell Ages Ages.Diagram

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Bits} {α : unitInterval}
  {T : Time} {y : ℤ} {k : ℕ} {l : List ℤ} {p z : ℝ}

/-- Price a stay at a and a side step at b. The words of length k cost (a+2b)^k. -/
lemma word_prices (a b : ℝ) (k : ℕ) :
    ∑ l ∈ moveWords k, a ^ l.count 0 * b ^ sideSteps l = (a + 2 * b) ^ k := by
  induction k with
  | zero => simp [moveWords, sideSteps]
  | succ k ih =>
    rw [moveWords, Finset.sum_image fun _ _ _ _ h => putMove_injective h, Finset.sum_product,
      pow_succ', ← ih, Finset.mul_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [show letters = {-1,0,1} from rfl, Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
    simp [putMove, sideSteps, pow_succ]
    ring

lemma poisson_prices (T : Time) (r : ℝ) :
    HasSum (fun k => (poissonMeasure T).real {k} * r ^ k) (Real.exp (T * (r - 1))) := by
  have h := (NormedSpace.expSeries_div_hasSum_exp ((T : ℝ) * r)).mul_left (Real.exp (-(T : ℝ)))
  rw [← Real.exp_eq_exp_ℝ, ← Real.exp_add] at h
  convert h using 1
  · funext k
    rw [poissonMeasure_real_singleton, mul_pow]
    ring
  · congr 1
    ring

/-- **E:power-path-exp for every path.** On (0,T], price each stay of a path at a and each side
step at b. If c times the price is at least one on all words of G, then a path with its word in G
exists with probability at most c exp(T(a+2αb-1)). No path is assumed to be optimal. -/
theorem every_path (h : MarkedClocks α P N B) (T : Time) (y : ℤ) (G : Set (List ℤ))
    {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hG : ∀ l ∈ G, 1 ≤ c * (a ^ l.count 0 * b ^ sideSteps l)) :
    P.real {ω | ∃ l ∈ G, walks (N ω) (B ω) 0 y (Ioc 0 T) l} ≤
      c * Real.exp (T * (a + 2 * (α * b) - 1)) := by
  classical
  have hα : 0 ≤ (α : ℝ) := α.2.1
  let E := fun l => {ω | walks (N ω) (B ω) 0 y (Ioc 0 T) l}
  let f := fun k : ℕ => c * ((poissonMeasure T).real {k} * (a + 2 * (α * b)) ^ k)
  have hf0 (k : ℕ) : 0 ≤ f k := by
    unfold f
    have := measureReal_nonneg (μ := poissonMeasure T) (s := {k})
    positivity
  have hs : HasSum f (c * Real.exp (T * (a + 2 * (α * b) - 1))) :=
    (poisson_prices T _).mul_left c
  have hsub : {ω | ∃ l ∈ G, walks (N ω) (B ω) 0 y (Ioc 0 T) l} ⊆
      ⋃ k, ⋃ l ∈ (moveWords k).filter (· ∈ G), E l := by
    rintro ω ⟨l,hl,hw⟩
    obtain ⟨x,q,hr⟩ := id hw
    exact mem_iUnion.mpr ⟨l.length,mem_iUnion₂.mpr
      ⟨l,Finset.mem_filter.mpr ⟨route_word hr,hl⟩,hw⟩⟩
  have hlayer (k : ℕ) : P (⋃ l ∈ (moveWords k).filter (· ∈ G), E l) ≤ ENNReal.ofReal (f k) := by
    refine (measure_biUnion_finset_le _ _).trans ?_
    have hle : ∀ l ∈ (moveWords k).filter (· ∈ G), P (E l) ≤ ENNReal.ofReal
        (c * ((poissonMeasure T).real {k} * (a ^ l.count 0 * (α * b) ^ sideSteps l))) := by
      intro l hl
      obtain ⟨hk,hg⟩ := Finset.mem_filter.mp hl
      refine (walks_mass h T y hk).trans (ENNReal.ofReal_le_ofReal ?_)
      have hn : 0 ≤ (poissonMeasure T).real {k} * (α : ℝ) ^ sideSteps l := by positivity
      refine (le_mul_of_one_le_right hn (hG l hg)).trans_eq ?_
      rw [mul_pow]
      ring
    refine (Finset.sum_le_sum hle).trans ?_
    rw [← ENNReal.ofReal_sum_of_nonneg fun l _ => by positivity]
    refine ENNReal.ofReal_le_ofReal ?_
    refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      fun l _ _ => by positivity).trans_eq ?_
    rw [← Finset.mul_sum, ← Finset.mul_sum, word_prices]
  refine ENNReal.toReal_le_of_le_ofReal (hs.nonneg hf0) ?_
  refine (measure_mono hsub).trans ((measure_iUnion_le _).trans ?_)
  refine (tsum_le_tsum hlayer).trans_eq ?_
  rw [← ENNReal.ofReal_tsum_of_nonneg hf0 hs.summable, hs.tsum_eq]

lemma sum_steps (l : List ℤ) (h : ∀ c ∈ l, c ∈ letters) : |l.sum| ≤ (sideSteps l : ℤ) := by
  induction l with
  | nil => simp [sideSteps]
  | cons c l ih =>
    have hi := ih fun c hc => h c (List.mem_cons_of_mem _ hc)
    have hc := h c List.mem_cons_self
    have hs : sideSteps (c :: l) = sideSteps l + if c = 0 then 0 else 1 := by
      by_cases hc : c = 0 <;> simp [sideSteps, hc]
    rw [hs, List.sum_cons]
    simp only [letters, Finset.mem_insert, Finset.mem_singleton] at hc
    rw [abs_le] at hi ⊢
    rcases hc with rfl | rfl | rfl <;> push_cast <;> simp <;> omega

lemma word_letters (h : l ∈ moveWords k) : ∀ c ∈ l, c ∈ letters := by
  induction k generalizing l with
  | zero => simp [moveWords] at h; simp [h]
  | succ k ih =>
    cases l with
    | nil => simp
    | cons c l =>
      obtain ⟨hc,hl⟩ := moveWords_cons.mp h
      intro d hd
      rcases List.mem_cons.mp hd with rfl | hd
      · exact hc
      · exact ih hl d hd

/-- A reachable start and its score read off the word of some path. -/
lemma score_word (X : Diagram Ω) {ω : Ω} (hn : good (X.N ω)) {x : ℤ} {q : ℝ}
    (hq : X.HasScore 0 p 0 x 0 ω q) :
    ∃ l, walks (X.N ω) (X.B ω) 0 0 (Ioc 0 (X.physical p)) l ∧
      |(x : ℝ)| ≤ sideSteps l ∧ q = X.d * l.count 0 - X.drift * p := by
  obtain ⟨k,hk,rfl⟩ := hq
  rw [ScoreSupply.window] at hk
  obtain ⟨cs,hcs⟩ := ((passage_coe hn (show (0 : Time) ≤ X.physical p from bot_le)).mp hk).1
  have he := route_value hcs
  simp only [wordValue, Prod.mk.injEq, true_and, zero_add] at he
  refine ⟨cs,⟨x,k,hcs⟩,?_,?_⟩
  · rw [he.1]
    exact_mod_cast sum_steps cs (word_letters (route_word hcs))
  · rw [he.2, zero_mul, add_zero, Int.cast_natCast]

/-- **The tail over all reachable starts, uniformly in the fraction.** The duration is counted
on the sticky clock. The three cases are a far start, a large score and a small score. -/
theorem reach_tail (X : Diagram Ω) (hp : 0 ≤ p) (hz : 12 * (1 + p) ≤ z) :
    X.law.real {ω | ∃ (x : ℤ) (q : ℝ), X.HasScore 0 p 0 x 0 ω q ∧
      (z < |(x : ℝ)| ∨ z < |q|)} ≤ 3 * Real.exp (-(1 / 2) * z) := by
  have hd := X.d_pos
  have hα := X.pos
  have hq : X.d ^ 2 = (X.α : ℝ) := Real.sq_sqrt hα.le
  have hd1 : X.d ≤ 1 := by nlinarith [X.α.2.2]
  let T := X.physical p
  have hT : (T : ℝ) = p / X.d ^ 2 := ScoreSupply.clock X hp
  have hdr : X.drift = X.d * ((1 - X.d ^ 2) / X.d ^ 2) := by rw [hq]; rfl
  let S := fun G : Set (List ℤ) =>
    {ω | ∃ l ∈ G, walks (X.N ω) (X.B ω) 0 0 (Ioc 0 T) l}
  let G₁ : Set (List ℤ) := {l | z < sideSteps l}
  let G₂ : Set (List ℤ) := {l | z < X.d * l.count 0 - X.drift * p}
  let G₃ : Set (List ℤ) := {l | z < X.drift * p - X.d * l.count 0}
  have hupper (v : ℝ) (hv : |v| ≤ 1) : Real.exp v ≤ 1 + v + v ^ 2 := by
    linarith [(abs_le.mp (Real.abs_exp_sub_one_sub_id_le hv)).2]
  have hTn : 0 ≤ (T : ℝ) := T.2
  have e0 : (T : ℝ) * X.d ^ 2 = p := by rw [hT]; field_simp
  have e1 : (T : ℝ) * X.d - X.drift * p = X.d * p := by rw [hT, hdr]; field_simp; ring
  have b1 : X.law.real (S G₁) ≤ Real.exp (-(1 / 2) * z) := by
    have h := every_path X.clocks T 0 G₁ zero_le_one (Real.exp_pos 1).le
      (Real.exp_pos (-z)).le fun l hl => by
        rw [one_pow, one_mul, ← Real.exp_natCast_mul, ← Real.exp_add]
        exact Real.one_le_exp (by linarith [show z < sideSteps l from hl])
    refine h.trans ?_
    rw [← Real.exp_add, ← hq]
    refine Real.exp_le_exp.mpr ?_
    have he : (T : ℝ) * (1 + 2 * (X.d ^ 2 * Real.exp 1) - 1) = 2 * p * Real.exp 1 := by
      linear_combination 2 * Real.exp 1 * e0
    have h3 : Real.exp 1 ≤ 3 := by linarith [hupper 1 (by simp)]
    rw [he]
    nlinarith
  have b2 : X.law.real (S G₂) ≤ Real.exp (-(1 / 2) * z) := by
    have h := every_path X.clocks T 0 G₂ (Real.exp_pos X.d).le zero_le_one
      (Real.exp_pos (-z - X.drift * p)).le fun l hl => by
        rw [one_pow, mul_one, ← Real.exp_natCast_mul, ← Real.exp_add]
        exact Real.one_le_exp (by
          linarith [show z < X.d * l.count 0 - X.drift * p from hl])
    refine h.trans ?_
    rw [← Real.exp_add, ← hq]
    refine Real.exp_le_exp.mpr ?_
    have hu := mul_le_mul_of_nonneg_left (hupper X.d (by rwa [abs_of_pos hd])) hTn
    nlinarith
  have b3 : X.law.real (S G₃) ≤ Real.exp (-(1 / 2) * z) := by
    have h := every_path X.clocks T 0 G₃ (Real.exp_pos (-X.d)).le zero_le_one
      (Real.exp_pos (-z + X.drift * p)).le fun l hl => by
        rw [one_pow, mul_one, ← Real.exp_natCast_mul, ← Real.exp_add]
        exact Real.one_le_exp (by
          linarith [show z < X.drift * p - X.d * l.count 0 from hl])
    refine h.trans ?_
    rw [← Real.exp_add, ← hq]
    refine Real.exp_le_exp.mpr ?_
    have hu := mul_le_mul_of_nonneg_left (hupper (-X.d) (by rwa [abs_neg, abs_of_pos hd])) hTn
    have hn := mul_nonneg hd.le hp
    nlinarith
  have hsub : X.law.real {ω | ∃ (x : ℤ) (q : ℝ), X.HasScore 0 p 0 x 0 ω q ∧
      (z < |(x : ℝ)| ∨ z < |q|)} ≤ X.law.real (S G₁ ∪ (S G₂ ∪ S G₃)) := by
    refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
    filter_upwards [search_event X.clocks.1] with ω hω hm
    obtain ⟨x,q,hs,hz⟩ := hm
    obtain ⟨l,hw,hx,rfl⟩ := score_word X hω.1 hs
    rcases hz with hz | hz
    · exact Or.inl ⟨l,hz.trans_le hx,hw⟩
    · rcases lt_abs.mp hz with hz | hz
      · exact Or.inr (Or.inl ⟨l,hz,hw⟩)
      · exact Or.inr (Or.inr ⟨l,by rwa [neg_sub] at hz,hw⟩)
  refine hsub.trans ((measureReal_union_le _ _).trans ?_)
  linarith [measureReal_union_le (μ := X.law) (S G₂) (S G₃)]

end TetrominoDeposition.Mix
