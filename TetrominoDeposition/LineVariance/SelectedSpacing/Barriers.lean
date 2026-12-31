/-
Le Chen. T:line-variance, L:jar-spacing. Silent blocks of width twenty and the component
load, Chapter 13. The block estimates extend Cell/SidePairs, NoQuietPair and ShelterTail to the
twenty-site neighbourhood.
-/
module

public import TetrominoDeposition.LineVariance.SelectedSpacing.SpacingTarget
public import TetrominoDeposition.Cell.GridFailure

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal

namespace TetrominoDeposition.LineVariance.SelectedSpacing

open Graphical

open Cell.Competition (loadOn load_law largeBlock large_card load_tail sliceEnd slice_width
  slice_bounds)
open scoped Topology

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {n : Counts} {s t T : Time} {a : ℤ} {i k : ℕ}

/-- Block j on the indicated side of a. Its nearest site is 20j+1 steps away. -/
def site (a : ℤ) (side : Bool) (j : ℕ) (r : Fin 20) : ℤ :=
  let d := 20 * (j:ℤ) + r.val + 1
  if side then a + d else a - d

lemma site_inj (a : ℤ) (side : Bool) :
    Injective (fun z : Σ _ : ℕ, Fin 20 => site a side z.1 z.2) := by
  rintro ⟨j,r⟩ ⟨l,u⟩ h
  have eq : j = l ∧ r.val = u.val := by
    cases side <;> simp [site] at h <;> omega
  rw [eq.1,Fin.ext eq.2]

def block (a : ℤ) (side : Bool) (j : ℕ) : Finset ℤ := Finset.univ.image (site a side j)

lemma inside_inj (a : ℤ) (side : Bool) (j : ℕ) : Injective (site a side j) := by
  intro x y e
  apply Fin.ext
  cases side <;> simp [site] at e <;> omega

lemma block_card (a : ℤ) (side : Bool) (j : ℕ) : (block a side j).card = 20 := by
  rw [block,Finset.card_image_of_injective _ (inside_inj _ _ _)]
  simp

def weight (n : Counts) (s t : Time) (a : ℤ) (side : Bool) (j : ℕ) :=
  loadOn n s t (block a side j)

lemma independent (h : Clocks P N) (s t : Time) (a : ℤ) (side : Bool) :
    iIndepFun (fun j ω => weight (N ω) s t a side j) P := by
  let F := fun x : Fin 20 → Time → ℕ => ∑ r : Fin 20, (x r t - x r s)
  have hf : Measurable F := by
    unfold F
    fun_prop
  have hi := Cell.regroup (K:=fun _ : ℕ => Fin 20) h.1 h.2.2.1 (site a side) (site_inj a side)
  have hw (j : ℕ) (ω : Ω) : weight (N ω) s t a side j =
      F (fun r => N ω (site a side j r)) := by
    rw [weight,loadOn,block,Finset.sum_image (inside_inj _ _ _).injOn]
  simp only [hw]
  exact hi.comp (fun _ => F) (fun _ => hf)

def noQuiet (N : Ω → Counts) (s t : Time) (j : ℤ) (side : Bool) (k : ℕ) :=
  ⋂ i ∈ Finset.range k, {ω | weight (N ω) s t j side i ≠ 0}

lemma positive_mass (h : Clocks P N) (hst : s ≤ t) (j : ℤ) (side : Bool) (i : ℕ) :
    P.real {ω | weight (N ω) s t j side i ≠ 0} =
      1 - Real.exp (-(20*((t-s:Time):ℝ))) := by
  have g := load_law h hst (block j side i)
  rw [block_card] at g
  have he := g.measureReal_eq (p:=fun n => n ≠ 0) ((measurableSet_singleton 0).compl)
  refine he.trans ?_
  rw [show {n : ℕ | n ≠ 0} = ({0} : Set ℕ)ᶜ from rfl,
    measureReal_compl (measurableSet_singleton _),probReal_univ]
  simp [poissonMeasure_real_singleton]

lemma noQuiet_mass (h : Clocks P N) (hst : s ≤ t) (j : ℤ) (side : Bool) (k : ℕ) :
    P.real (noQuiet N s t j side k) = (1 - Real.exp (-(20*((t-s:Time):ℝ)))) ^ k := by
  have he : P (noQuiet N s t j side k) =
      ∏ i ∈ Finset.range k, P {ω | weight (N ω) s t j side i ≠ 0} :=
    iIndepFun_iff_measure_inter_preimage_eq_mul.mp (independent h s t j side)
      (Finset.range k) (sets:=fun _ => {a | a ≠ 0}) fun _ _ => (to_countable _).measurableSet
  rw [measureReal_def,he,ENNReal.toReal_prod]
  simp only [← measureReal_def,positive_mass h hst,Finset.prod_const,Finset.card_range]

lemma noQuiet_bound (h : Clocks P N) (hst : s ≤ t) (hw : t-s ≤ 1)
    (j : ℤ) (side : Bool) (k : ℕ) :
    P.real (noQuiet N s t j side k) ≤ Real.exp (-Real.exp (-20) * k) := by
  have hl : ((t-s:Time):ℝ) ≤ 1 := by exact_mod_cast hw
  have he : Real.exp (-20) ≤ Real.exp (-(20*((t-s:Time):ℝ))) :=
    Real.exp_le_exp.mpr (by linarith)
  rw [noQuiet_mass h hst,mul_comm _ (k:ℝ),Real.exp_natCast_mul]
  apply pow_le_pow_left₀
  · exact sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by simp))
  · linarith [Real.add_one_le_exp (-Real.exp (-20))]

lemma silent {j : ℕ} {side : Bool}
    (hz : weight n (sliceEnd T i) (sliceEnd T (i+1)) a side j = 0)
    (r : Fin 20) : multiplicity n T i (site a side j r) = 0 := by
  have hm : site a side j r ∈ block a side j :=
    Finset.mem_image.mpr ⟨r,Finset.mem_univ _,rfl⟩
  have hl := Finset.single_le_sum (f:=multiplicity n T i) (fun _ _ => Nat.zero_le _) hm
  exact Nat.eq_zero_of_le_zero (hl.trans hz.le)

/-- A component cannot cross a whole silent block, including when a
step joins two occupied sites at distance exactly 20. -/
lemma between {p q : ℕ}
    (hp : weight n (sliceEnd T i) (sliceEnd T (i+1)) a false p = 0)
    (hq : weight n (sliceEnd T i) (sliceEnd T (i+1)) a true q = 0)
    {x : ℤ} (hx : x ∈ component n T i a) :
    a - 20 * (p:ℤ) ≤ x ∧ x ≤ a + 20 * (q:ℤ) := by
  change Relation.ReflTransGen _ a x at hx
  induction hx with
  | refl => omega
  | @tail y z _ e ih =>
    obtain ⟨_,hz,h⟩ := e
    have hd := abs_le.mp h
    constructor
    · by_contra! he
      let r : Fin 20 := ⟨(a-20*(p:ℤ)-z-1).toNat,by omega⟩
      have eq : site a false p r = z := by simp only [site,r,Bool.false_eq_true,↓reduceIte]; omega
      exact (Nat.ne_of_gt hz) (eq ▸ silent hp r)
    · by_contra! he
      let r : Fin 20 := ⟨(z-a-20*(q:ℤ)-1).toNat,by omega⟩
      have eq : site a true q r = z := by simp only [site,r,↓reduceIte]; omega
      exact (Nat.ne_of_gt hz) (eq ▸ silent hq r)

def small (n : Counts) (T : Time) (i : ℕ) (a : ℤ) (m : ℕ) : Prop :=
  ∃ F : Finset ℤ, (F : Set ℤ) = component n T i a ∧ (∑ x ∈ F, multiplicity n T i x) ≤ m

omit [MeasurableSpace Ω] in
lemma quiet_of_not_mem (N : Ω → Counts) (s t : Time) (a : ℤ) (side : Bool)
    {ω : Ω} (hn : ω ∉ noQuiet N s t a side k) :
    ∃ j < k, weight (N ω) s t a side j = 0 := by
  by_contra! h
  exact hn (mem_iInter₂.mpr fun j hj => h j (Finset.mem_range.mp hj))

lemma small_tail (h : Clocks P N) (hT : 2 ≤ T) (hi : i < ⌈(T:ℝ)⌉₊)
    (hk : 1 ≤ k) (a : ℤ) :
    P.real {ω | ¬ small (N ω) T i a (20*(10*k))} ≤ 3 * Real.exp (-Real.exp (-20) * k) := by
  classical
  obtain ⟨hst,_,he⟩ := slice_bounds hT hi
  have hw := he.le.trans (slice_width hT).2
  let s := sliceEnd T i
  let t := sliceEnd T (i+1)
  let U := noQuiet N s t a false k
  let V := noQuiet N s t a true k
  let K := largeBlock a (10*k)
  let W := {ω | 20*(10*k) < loadOn (N ω) s t K}
  have sub : {ω | ¬ small (N ω) T i a (20*(10*k))} ⊆ U ∪ V ∪ W := by
    intro ω bad
    by_contra hn
    obtain ⟨p,hp,e⟩ := quiet_of_not_mem N s t a false (k:=k) (ω:=ω)
      (fun h => hn (Or.inl (Or.inl h)))
    obtain ⟨q,hq,f⟩ := quiet_of_not_mem N s t a true (k:=k) (ω:=ω)
      (fun h => hn (Or.inl (Or.inr h)))
    let F := K.filter (· ∈ component (N ω) T i a)
    apply bad
    refine ⟨F,?_,(Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)).trans
      (le_of_not_gt (show ω ∉ W from fun h => hn (Or.inr h)))⟩
    ext x
    simp only [F,Finset.mem_coe,Finset.mem_filter,and_iff_right_iff_imp]
    intro hx
    have hb := between (n:=N ω) (T:=T) (i:=i) e f hx
    simp only [K,largeBlock,Finset.mem_Icc]
    omega
  have hl := load_tail h hst hw (show 1 ≤ 10*k by omega) K (large_card a (10*k)).le
  have exp_le : Real.exp (-Real.exp (-2) * (↑(10*k) : ℝ)) ≤ Real.exp (-Real.exp (-20)*k) := by
    apply Real.exp_le_exp.mpr
    have hh : Real.exp (-20) ≤ Real.exp (-2) := Real.exp_le_exp.mpr (by norm_num)
    rw [neg_mul,neg_mul,neg_le_neg_iff]
    exact mul_le_mul hh (by exact_mod_cast (show k ≤ 10*k by omega))
      (by positivity) (by positivity)
  have hs := (measureReal_union_le U V (μ:=P)).trans
    (add_le_add (noQuiet_bound h hst hw a false k) (noQuiet_bound h hst hw a true k))
  exact (measureReal_mono sub).trans ((measureReal_union_le _ _).trans
    ((add_le_add hs (hl.trans exp_le)).trans_eq (by ring)))

/-- The bound at each fixed anchor tends to zero with the budget.
Take the countable intersection before restricting the search box. -/
lemma all_finite (h : Clocks P N) (hT : 2 ≤ T) :
    ∀ᵐ ω ∂P, ∀ i : ℕ, i < ⌈(T:ℝ)⌉₊ → ∀ a : ℤ, (component (N ω) T i a).Finite := by
  refine ae_all_iff.mpr fun i => ae_all_iff.mpr fun hi => ae_all_iff.mpr fun a => ?_
  rw [ae_iff, ← measureReal_eq_zero_iff]
  refine le_antisymm ?_ measureReal_nonneg
  have ht := (Real.tendsto_exp_neg_atTop_nhds_zero.comp
    ((tendsto_natCast_atTop_atTop (R:=ℝ)).const_mul_atTop (Real.exp_pos (-20)))).const_mul 3
  rw [mul_zero] at ht
  apply ge_of_tendsto ht
  filter_upwards [eventually_ge_atTop 1] with k hk
  simp only [comp_apply,← neg_mul]
  refine le_trans (measureReal_mono ?_) (small_tail h hT hi hk a)
  rintro ω hω ⟨F,he,_⟩
  exact hω (he ▸ F.finite_toSet)

end TetrominoDeposition.LineVariance.SelectedSpacing
