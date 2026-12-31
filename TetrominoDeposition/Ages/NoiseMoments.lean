/-
Le Chen. Moments of the additive noise given the sticky stream. Given E the greedy pieces are
fixed; the supported counts on them are independent Poisson counts at distinct sites, so the
centred count has conditional mean zero and conditional variance (1-α) times the duration.
Book, Chapter 14 ("These choices use E only. The conditional variance of the centred additive
noise is at most C''_J D_r"). Part of the proof of NoiseSupply.
-/
module

public import TetrominoDeposition.Ages.NoiseRoute
public import TetrominoDeposition.Ages.NoisePoisson
public import TetrominoDeposition.Ages.KernelProof

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal

namespace TetrominoDeposition.Ages.Diagram

open Graphical Cell _root_.TetrominoDeposition.Ages.Noise

variable {Ω : Type*} [MeasurableSpace Ω] (X : Diagram Ω)

/-- The sticky stream E and the supported stream S. -/
def sticky (ω : Ω) : Counts := stream true (X.N ω) (X.B ω)
def supported (ω : Ω) : Counts := stream false (X.N ω) (X.B ω)

lemma streams_spec :
    (∀ p : ℤ × Bool, Measurable fun ω => stream p.2 (X.N ω) (X.B ω) p.1) ∧
    iIndepFun (fun (p : ℤ × Bool) ω => stream p.2 (X.N ω) (X.B ω) p.1) X.law ∧
    (∀ᵐ ω ∂X.law, regular (X.N ω) ∧ ∀ e, regular (stream e (X.N ω) (X.B ω))) ∧
    ∀ t, ∀ᵐ ω ∂X.law, ∀ i, ¬ ring (X.N ω) i t ∧ ∀ e, ¬ ring (stream e (X.N ω) (X.B ω)) i t := by
  obtain ⟨hm, hi, -, -, hr, hq⟩ := independentStreams.2 X.α Ω X.law X.N X.B X.clocks
  exact ⟨hm, hi, hr, hq⟩

lemma sticky_meas : Measurable X.sticky :=
  Measurable.of_eval fun j => X.streams_spec.1 (j, true)

lemma supported_meas : Measurable X.supported :=
  Measurable.of_eval fun j => X.streams_spec.1 (j, false)

/-- The two colours are independent as whole families. -/
lemma sticky_supported : IndepFun X.sticky X.supported X.law := by
  obtain ⟨hm, hi, -, -⟩ := X.streams_spec
  have h := hi.indepFun_set {p : ℤ × Bool | p.2 = true} {p | p.2 = false}
    (Set.disjoint_left.mpr fun p h1 h2 => by simp_all) hm
  let φ : (c : Bool) → ({p : ℤ × Bool | p.2 = c} → Time → ℕ) → Counts :=
    fun c v j => v ⟨(j, c), rfl⟩
  have hφ (c : Bool) : Measurable (φ c) :=
    Measurable.of_eval fun j => measurable_pi_apply _
  have h2 := h.comp (hφ true) (hφ false)
  have e1 : X.sticky = φ true ∘ fun ω (i : {p : ℤ × Bool | p.2 = true}) =>
      stream i.1.2 (X.N ω) (X.B ω) i.1.1 := funext fun _ => rfl
  have e2 : X.supported = φ false ∘ fun ω (i : {p : ℤ × Bool | p.2 = false}) =>
      stream i.1.2 (X.N ω) (X.B ω) i.1.1 := funext fun _ => rfl
  rw [e1, e2]
  exact h2

/-- Supported counts at distinct sites are independent. -/
lemma supported_pair {a b : ℤ} (hab : a ≠ b) :
    IndepFun (fun ω => X.supported ω a) (fun ω => X.supported ω b) X.law := by
  obtain ⟨-, hi, -, -⟩ := X.streams_spec
  exact hi.indepFun (show ((a, false) : ℤ × Bool) ≠ (b, false) by simp [hab])

lemma one_sub_alpha : ((1 - fraction X.α : ℝ≥0) : ℝ) = 1 - (X.α : ℝ) := by
  rw [NNReal.coe_sub (show fraction X.α ≤ 1 from X.α.property.2)]
  rfl

/-- The pieces of the greedy path add up to its duration. -/
lemma telescope (e : Counts) (f : ℕ → ℤ) (T v : Time) (m : ℕ) :
    ∑ j ∈ Finset.range (m+1), ((Noise.top e f T v j : ℝ) - low e f T v m j) = v := by
  rw [Finset.sum_range_succ]
  have h1 : ∑ j ∈ Finset.range m, ((Noise.top e f T v j : ℝ) - low e f T v m j) =
      ∑ j ∈ Finset.range m, ((Noise.top e f T v j : ℝ) - Noise.top e f T v (j+1)) :=
    Finset.sum_congr rfl fun j hj => by rw [low, ite_eq_left (Finset.mem_range.mp hj)]
  rw [h1, Finset.sum_range_sub' (fun j => (Noise.top e f T v j : ℝ)), low, ite_eq_right (lt_irrefl m)]
  simp only [NNReal.coe_zero, sub_zero, Noise.top]
  ring

/-- Given the sticky stream, the supported count along the greedy path is
centred at `(1-α)T` with variance `(1-α)T`. -/
lemma along_moments (e : Counts) (f : ℕ → ℤ) (m : ℕ)
    (hf : ∀ j ≤ m, ∀ k ≤ m, f j = f k → j = k) (T : Time) :
    Integrable (fun ω => (along (X.supported ω) e f T T m : ℝ) - (1 - (X.α:ℝ)) * T) X.law ∧
    Integrable (fun ω => ((along (X.supported ω) e f T T m : ℝ) - (1 - (X.α:ℝ)) * T)^2) X.law ∧
    (∫ ω, ((along (X.supported ω) e f T T m : ℝ) - (1 - (X.α:ℝ)) * T) ∂X.law) = 0 ∧
    (∫ ω, ((along (X.supported ω) e f T T m : ℝ) - (1 - (X.α:ℝ)) * T)^2 ∂X.law) =
      (1 - (X.α:ℝ)) * T := by
  obtain ⟨-, -, hreg, hquiet⟩ := X.streams_spec
  let lo : ℕ → Time := fun j => low e f T T m j
  let hi : ℕ → Time := fun j => Noise.top e f T T j
  let Z : ℕ → Ω → ℕ := fun j ω => X.supported ω (f j) (hi j) - X.supported ω (f j) (lo j)
  let r : ℕ → Time := fun j => intensity X.α false * (hi j - lo j)
  have hlaw : ∀ j ∈ Finset.range (m+1), HasLaw (Z j) (poissonMeasure (r j)) X.law :=
    fun j _ => stream_law X.clocks (f j) false (low_le_top e f T T m j)
  have hφ (t s : Time) : Measurable fun c : Time → ℕ => c t - c s :=
    Measurable.comp (g := fun p : ℕ × ℕ => p.1 - p.2) (f := fun c : Time → ℕ => (c t, c s))
      (measurable_of_countable _) ((measurable_pi_apply t).prodMk (measurable_pi_apply s))
  have hind : ∀ j ∈ Finset.range (m+1), ∀ k ∈ Finset.range (m+1), j ≠ k →
      IndepFun (Z j) (Z k) X.law := by
    intro j hj k hk hjk
    have hne : f j ≠ f k := fun h => hjk (hf j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
      k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) h)
    exact (X.supported_pair hne).comp (hφ (hi j) (lo j)) (hφ (hi k) (lo k))
  obtain ⟨i1, i2, a1, a2⟩ := centred_sum (Finset.range (m+1)) hlaw hind
  have hsum : ∑ j ∈ Finset.range (m+1), (r j : ℝ) = (1 - (X.α:ℝ)) * T := by
    have hr (j : ℕ) : (r j : ℝ) = (1 - (X.α:ℝ)) * ((Noise.top e f T T j : ℝ) - low e f T T m j) := by
      simp only [r, intensity, Bool.false_eq_true, ite_false, NNReal.coe_mul, X.one_sub_alpha]
      rw [NNReal.coe_sub (low_le_top e f T T m j)]
    simp only [hr, ← Finset.mul_sum, telescope]
  have hae : (fun ω => (along (X.supported ω) e f T T m : ℝ) - (1 - (X.α:ℝ)) * T) =ᵐ[X.law]
      fun ω => ∑ j ∈ Finset.range (m+1), ((Z j ω : ℝ) - r j) := by
    have hq : ∀ᵐ ω ∂X.law, ∀ j : ℕ, ¬ ring (X.supported ω) (f j) (hi j) :=
      ae_all_iff.mpr fun j => (hquiet (hi j)).mono fun ω h => (h (f j)).2 false
    filter_upwards [hreg, hq] with ω hr hq
    rw [Finset.sum_sub_distrib, hsum, along, Nat.cast_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [cnt_eq (s := X.supported ω) (hr.2 false) (top_le_start e f T T j) (hq j)]
  have hae2 : (fun ω => ((along (X.supported ω) e f T T m : ℝ) - (1 - (X.α:ℝ)) * T)^2) =ᵐ[X.law]
      fun ω => (∑ j ∈ Finset.range (m+1), ((Z j ω : ℝ) - r j))^2 :=
    hae.mono fun ω h => congrArg (· ^ 2) h
  refine ⟨i1.congr hae.symm, i2.congr hae2.symm, ?_, ?_⟩
  · rw [integral_congr_ae hae, a1]
  · rw [integral_congr_ae hae2, a2, hsum]

/-- The supported count of one site at a fixed time is square integrable. -/
lemma supported_memLp (a : ℤ) (T : Time) :
    MemLp (fun ω => (X.supported ω a T : ℝ)) 2 X.law := by
  obtain ⟨-, -, hreg, -⟩ := X.streams_spec
  have hl := stream_law X.clocks a false (zero_le (a := T))
  have hae : (fun ω => X.supported ω a T) =ᵐ[X.law]
      fun ω => stream false (X.N ω) (X.B ω) a T - stream false (X.N ω) (X.B ω) a 0 := by
    filter_upwards [hreg] with ω hr
    rw [((hr.2 false) a).1, Nat.sub_zero]
    rfl
  have hl' := hl.congr hae
  exact (memLp_two_iff_integrable_sq ((measurable_of_countable (fun n : ℕ => (n:ℝ))).comp_aemeasurable
    hl'.aemeasurable).aestronglyMeasurable).mpr (poisson_square hl').1

/-- The additive noise is square integrable. -/
lemma noise_memLp (f : ℕ → ℤ) (T : Time) (m : ℕ) (c0 : ℝ) :
    MemLp (fun ω => X.d * (along (X.supported ω) (X.sticky ω) f T T m : ℝ) - c0) 2 X.law := by
  have hg : MemLp (fun ω => X.d * ∑ j ∈ Finset.range (m+1), (X.supported ω (f j) T : ℝ) + |c0|)
      2 X.law :=
    ((memLp_finsetSum _ fun j _ => X.supported_memLp (f j) T).const_mul X.d).add (memLp_const _)
  have hm : Measurable fun ω => (along (X.supported ω) (X.sticky ω) f T T m : ℝ) :=
    measurable_from_top.comp (measurable_along X.supported_meas X.sticky_meas measurable_const f T m)
  refine hg.of_le ((hm.const_mul X.d).sub measurable_const).aestronglyMeasurable
    (Eventually.of_forall fun ω => ?_)
  have hd := X.d_pos
  have hle : (along (X.supported ω) (X.sticky ω) f T T m : ℝ) ≤
      ∑ j ∈ Finset.range (m+1), (X.supported ω (f j) T : ℝ) := by
    rw [along, Nat.cast_sum]
    exact Finset.sum_le_sum fun j _ => by exact_mod_cast cnt_le _ _ _ _ _
  have h0 : (0:ℝ) ≤ along (X.supported ω) (X.sticky ω) f T T m := Nat.cast_nonneg _
  rw [Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (by positivity : (0:ℝ) ≤ X.d * ∑ j ∈ Finset.range (m+1),
      (X.supported ω (f j) T : ℝ) + |c0|)]
  refine (abs_sub _ _).trans ?_
  rw [abs_of_nonneg (by positivity : (0:ℝ) ≤ X.d * along (X.supported ω) (X.sticky ω) f T T m)]
  gcongr

/-- Integrals over sticky events of a function of both colours, by
independence: the inner integral over the supported colour is constant. -/
lemma noise_fubini {Φ : Counts × Counts → ℝ} (hΦ : Measurable Φ) {c : ℝ}
    (hc : ∀ e, (∫ ω, Φ (e, X.supported ω) ∂X.law) = c)
    (hint : Integrable (fun ω => Φ (X.sticky ω, X.supported ω)) X.law)
    {U : Set Counts} (hU : MeasurableSet U) :
    (∫ ω in X.sticky ⁻¹' U, Φ (X.sticky ω, X.supported ω) ∂X.law) =
      c * X.law.real (X.sticky ⁻¹' U) := by
  have hE := X.sticky_meas
  have hS := X.supported_meas
  have hg : Measurable fun ω => (X.sticky ω, X.supported ω) := hE.prodMk hS
  have hmap : X.law.map (fun ω => (X.sticky ω, X.supported ω)) =
      (X.law.map X.sticky).prod (X.law.map X.supported) :=
    (indepFun_iff_map_prod_eq_prod_map_map hE.aemeasurable hS.aemeasurable).mp X.sticky_supported
  have hpre : (fun ω => (X.sticky ω, X.supported ω)) ⁻¹' (U ×ˢ univ) = X.sticky ⁻¹' U := by
    ext ω
    simp
  have hint' : Integrable Φ ((X.law.map X.sticky).prod (X.law.map X.supported)) := by
    rw [← hmap]
    exact (integrable_map_measure hΦ.aestronglyMeasurable hg.aemeasurable).mpr hint
  have hin (e : Counts) : (∫ s, Φ (e, s) ∂X.law.map X.supported) = c := by
    rw [integral_map hS.aemeasurable (f := fun s => Φ (e, s))
      (hΦ.comp measurable_prodMk_left).aestronglyMeasurable]
    exact hc e
  calc (∫ ω in X.sticky ⁻¹' U, Φ (X.sticky ω, X.supported ω) ∂X.law)
      = ∫ p in U ×ˢ univ, Φ p ∂X.law.map (fun ω => (X.sticky ω, X.supported ω)) := by
        rw [MeasureTheory.setIntegral_map (hU.prod MeasurableSet.univ) hΦ.aestronglyMeasurable
          hg.aemeasurable, hpre]
    _ = ∫ e in U, ∫ s in univ, Φ (e, s) ∂X.law.map X.supported ∂X.law.map X.sticky := by
        rw [hmap, setIntegral_prod Φ hint'.integrableOn]
    _ = c * X.law.real (X.sticky ⁻¹' U) := by
        simp only [Measure.restrict_univ, hin, setIntegral_const, smul_eq_mul]
        rw [map_measureReal_apply hE hU, mul_comm]

end TetrominoDeposition.Ages.Diagram
