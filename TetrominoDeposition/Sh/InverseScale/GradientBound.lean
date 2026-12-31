/-
Le Chen. T:sh-order. The last line of E:sh-variance-3: the gradient from the stationary
profile is within C/b(t) of the gradient from the flat profile, in mean (Chapter 20).
-/
module

public import TetrominoDeposition.Sh.InverseScale.GradientTry
public import TetrominoDeposition.Sh.InverseScale.GradientSum
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Sh.InverseScale

open Graphical Cell

universe u

attribute [local instance] wordSpace wordDiscrete

section Fixed

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {v C c t₀ κ : ℝ} {b : ℝ → ℝ}

/-- The chosen paths, read without the coin, give one step of the chain. -/
lemma step_of_chosen
    (hc : AnchorChosenPaths.{u} (fun t dir p => pick (κ * b t) t dir p.1) v b C c t₀)
    (h : Clocks P N) {s : Time} (hs : t₀ ≤ (s : ℝ)) :
    Step P N (pick (κ * b s) s true) s 1 v (b s) c C ∧
      Step P N (pick (κ * b s) s false) s (-1) v (b s) c C := by
  set κν := bernoulliMeasure true false unitInterval.half
  have H (y : ℤ) := (hc s hs).2 Ω P N h 0 y
  have back {φ : List ℤ → ℝ} (dir : Bool) (y : ℤ)
      (i : Integrable (fun p : Ω × Bool =>
        φ (pick (κ * b s) s dir (anchorSlab (N p.1) 0 s y))) (P.prod κν)) :
      Integrable (fun ω => φ (pick (κ * b s) s dir (anchorSlab (N ω) 0 s y))) P ∧
        ∫ p : Ω × Bool, φ (pick (κ * b s) s dir (anchorSlab (N p.1) 0 s y)) ∂P.prod κν =
          ∫ ω, φ (pick (κ * b s) s dir (anchorSlab (N ω) 0 s y)) ∂P := by
    refine ⟨?_, ?_⟩
    · exact i.of_comp_fst (IsProbabilityMeasure.ne_zero κν)
    · rw [integral_fun_fst (μ := P) (ν := κν)
        (fun ω => φ (pick (κ * b s) s dir (anchorSlab (N ω) 0 s y))), probReal_univ, one_smul]
  have sums (dir : Bool) (y : ℤ) := back (φ := fun w => (w.sum : ℝ)) dir y ((H y).2.1 dir)
  have exps (dir : Bool) (y : ℤ) :=
    back (φ := fun w => Real.exp (c * cost (b s) v s w)) dir y ((H y).2.2.2.2 dir).1
  have ends (dir : Bool) (y : ℤ) :
      ∫ ω, Real.exp (c * cost (b s) v s (pick (κ * b s) s dir (anchorSlab (N ω) 0 s y))) ∂P ≤ C :=
    (exps dir y).2.symm.trans_le ((H y).2.2.2.2 dir).2
  refine ⟨⟨pick_measurable _ _ _, fun y => (exps true y).1, ends true, fun y => (sums true y).1,
    fun y => ?_⟩, ⟨pick_measurable _ _ _, fun y => (exps false y).1, ends false,
    fun y => (sums false y).1, fun y => ?_⟩⟩
  · simp only [one_mul]
    exact (H y).2.2.1.trans_eq (sums true y).2
  · rw [integral_const_mul]
    have := (sums false y).2.symm.trans_le (H y).2.2.2.1
    linarith

/-- The mean shortfall of the flat height, from the lower tail. -/
lemma short_mean (hL : AnchorLaws.{u}) (hM : AnchorMoments.{u}) (h : Clocks P N) (hC : 0 < C)
    (hc : 0 < c) (hT : AnchorInverseTails P N v b C c t₀) {t : Time} (ht : t₀ ≤ (t : ℝ))
    (hB : 0 < b t) (i : ℤ) :
    Integrable (fun ω => flat (N ω) t i) P ∧
      ∫ ω, max (t * v - flat (N ω) t i) 0 ∂P ≤ 2 * (1 + 2 * C / c ^ 2) * b t := by
  have iF : Integrable (fun ω => flat (N ω) t i) P :=
    (flat_same hL h t i).integrable_iff.mpr (flat_int hM h t)
  have iD : Integrable (fun ω => t * v - flat (N ω) t i) P := (integrable_const _).sub iF
  refine ⟨iF, (mean_of_tail (m := 0) (iD.sup (integrable_const 0)) hB hc hC.le
    fun z hz => ?_).trans_eq (zero_add _)⟩
  refine (measureReal_mono fun ω hω => ?_).trans ((hT t ht t le_rfl z hz).2 i).2
  have hω : z * b t + 0 < max (t * v - flat (N ω) t i) 0 := hω
  have hz' : 0 < z * b t := mul_pos (by linarith) hB
  rcases lt_max_iff.mp hω with h' | h'
  · change z * b t < _ - flat (N ω) t i
    linarith
  · linarith

/-- The bound at one large time, with J attempts. -/
theorem bound_at (hL : AnchorLaws.{u}) (hM : AnchorMoments.{u}) {g : ℝ → ℝ} (hS : Speed.{u} g)
    (hb : AnchorInverse g b) {ν : Measure (Profile ℝ)} [IsProbabilityMeasure ν]
    (hA : AnchorAttains.{u} 0 ν) (hG : AnchorGain.{u} (g 0) ν) (h : Clocks P N) (hC : 0 < C)
    (hc : 0 < c) (hκ : 0 ≤ κ) (hT : AnchorInverseTails P N (g 0) b C c t₀)
    (hch : AnchorChosenPaths.{u} (fun t dir p => pick (κ * b t) t dir p.1) (g 0) b C c t₀)
    {δ A : ℝ} (hδ : 0 < δ) (hA0 : 0 < A)
    (hchain : ∀ (f : Counts → List ℤ) (s : Time) (e v B : ℝ), 0 < B → |e| = 1 →
      Step P N f s e v B c C → ∀ (j : ℕ) (y : ℤ),
      P.real {ω | e * ((chain f s (N ω) j y).sum : ℝ) ≤ c / 4 * (j * B ^ 2)} ≤
        Real.exp (-(δ * j)) ∧
      P.real {ω | A * (j * B) ≤ j * (s * v) - reward 1 (chain f s (N ω) j y)} ≤
        Real.exp (-(δ * j)))
    {t : Time} (t0 : 0 < t) {J : ℕ} (hJ : 1 ≤ J) (hJt : t₀ * J ≤ t) (ht₀ : 0 < t₀)
    (hsq : ∀ i : ℤ, let D := fun z : Profile ℝ × Ω => bond t i (z.1, N z.2)
      Integrable D (ν.prod P) ∧ Integrable (fun z => D z ^ 2) (ν.prod P) ∧
        ∫ z, D z ^ 2 ∂ν.prod P ≤ 1)
    {m : ℕ} (hm : (m : ℝ) ≤ 2 * (c / 4) * b t ^ 2) {ε : ℝ} (hε : 0 < ε)
    (hJε : 4 * Real.exp (-(δ * J)) ≤ ε ^ 2) :
    m * ∫ z, |bond t 0 (z.1, N z.2)| ∂ν.prod P ≤
      (20 * (1 + 2 * C / c ^ 2) + 8 * A * (1 + 4 * (1 - Real.exp (-δ))⁻¹)) * b t + m * ε := by
  classical
  have tR : (0 : ℝ) < t := by exact_mod_cast t0
  have B0 : 0 < b t := (hb.1 t tR).1
  have J1 : (1 : ℝ) ≤ J := by exact_mod_cast hJ
  have ht : t₀ ≤ (t : ℝ) := by nlinarith
  set v := g 0
  set K := 1 + 2 * C / c ^ 2
  let s := fun j : ℕ => t / (j : Time)
  let f := fun (j : ℕ) (dir : Bool) => pick (κ * b (s j)) (s j) dir
  let M := fun j : ℕ => N ⁻¹' miss (f j) (s j) v (b (s j)) A (c / 4) m j
  have mM (j : ℕ) : MeasurableSet (M j) :=
    h.1 (miss_meas (fun dir => pick_measurable _ _ dir) _ _ _ _ _ _ _)
  have sj {j : ℕ} (hj : j ∈ Finset.Icc 1 J) : 0 < s j ∧ t₀ ≤ (s j : ℝ) ∧ (s j : ℝ) ≤ t ∧
      (j : Time) * s j = t := by
    have hj := Finset.mem_Icc.mp hj
    have j1 : (1 : ℝ) ≤ j := by exact_mod_cast hj.1
    have jJ : (j : ℝ) ≤ J := by exact_mod_cast hj.2
    have j0 : (0 : ℝ) < j := by linarith
    have j0' : (0 : Time) < j := by exact_mod_cast hj.1
    have e : (s j : ℝ) = t / j := by simp [s]
    refine ⟨div_pos t0 j0', ?_, ?_, mul_div_cancel₀ t j0'.ne'⟩
    · rw [e, le_div_iff₀ j0]
      exact (mul_le_mul_of_nonneg_left jJ ht₀.le).trans hJt
    · rw [e]
      exact div_le_self tR.le j1
  have pM {j : ℕ} (hj : j ∈ Finset.Icc 1 J) : P.real (M j) ≤ 4 * Real.exp (-(δ * j)) := by
    obtain ⟨s0, hs, -, -⟩ := sj hj
    have hB : 0 < b (s j) := (hb.1 _ (by exact_mod_cast s0)).1
    obtain ⟨S₁, S₂⟩ := step_of_chosen hch h hs
    exact miss_prob (fun y => hchain _ _ 1 v _ hB (by norm_num) S₁ j y)
      (fun y => hchain _ _ (-1) v _ hB (by norm_num) S₂ j y)
  let I := fun (j : ℕ) (ω : Ω) => (M j).indicator (fun _ => (1 : ℝ)) ω
  have iI (j : ℕ) : Integrable (I j) P := (integrable_const (1 : ℝ)).indicator (mM j)
  have short (i : ℤ) := short_mean hL hM h hC hc hT ht B0 i
  have eF (i : ℤ) : ∫ ω, flat (N ω) t i ∂P = ∫ ω, flat (N ω) t 0 ∂P :=
    (flat_same hL h t i).integral_eq
  have iS (i : ℤ) : Integrable (fun ω => max (t * v - flat (N ω) t i) 0) P :=
    ((integrable_const _).sub (short i).1).sup (integrable_const 0)
  let q := fun (i : ℤ) (ω : Ω) => max (flat (N ω) t i - t * v) 0
  have iq (i : ℤ) : Integrable (q i) P :=
    ((short i).1.sub (integrable_const _)).sup (integrable_const 0)
  have eq' (i : ℤ) : ∫ ω, q i ω ∂P ≤ 2 * K * b t := by
    have e : ∀ ω, q i ω = max (t * v - flat (N ω) t i) 0 + (flat (N ω) t i - t * v) := by
      intro ω
      rcases le_total (flat (N ω) t i) (t * v) with h' | h'
      · simp only [q]
        rw [max_eq_right (by linarith), max_eq_left (by linarith)]
        ring
      · simp only [q]
        rw [max_eq_left (by linarith), max_eq_right (by linarith)]
        ring
    have a₁ := integral_add (iS i) ((short i).1.sub (integrable_const (μ := P) (t * v)))
    have a₂ := integral_sub (short i).1 (integrable_const (μ := P) ((t : ℝ) * v))
    simp only [integral_const, probReal_univ, one_smul] at a₂
    simp only [Pi.sub_apply] at a₁
    rw [integral_congr_ae (Eventually.of_forall e), a₁, a₂, eF]
    have := flat_mean hS h t
    linarith [(short i).2]
  let E := fun ω => 2 * A * b t * (1 + ∑ i ∈ Finset.Icc 1 J, I i ω) + q 0 ω + q m ω
  have iSum : Integrable (fun ω => ∑ i ∈ Finset.Icc 1 J, I i ω) P :=
    integrable_finsetSum _ fun i _ => iI i
  have iX : Integrable (fun ω => 2 * A * b t * (1 + ∑ i ∈ Finset.Icc 1 J, I i ω)) P :=
    ((integrable_const 1).add iSum).const_mul _
  have iE : Integrable E P := (iX.add (iq 0)).add (iq m)
  have I0 (i : ℕ) (ω : Ω) : 0 ≤ I i ω := indicator_nonneg (fun _ _ => zero_le_one) ω
  have E0 (ω : Ω) : 0 ≤ E ω := by
    have a₁ : 0 ≤ ∑ i ∈ Finset.Icc 1 J, I i ω := Finset.sum_nonneg fun i _ => I0 i ω
    have a₂ : 0 ≤ q 0 ω := le_max_right _ _
    have a₃ : 0 ≤ q m ω := le_max_right _ _
    simp only [E]
    positivity
  have mE : ∫ ω, E ω ∂P ≤
      2 * A * b t * (1 + 4 * (1 - Real.exp (-δ))⁻¹) + 4 * K * b t := by
    have a₁ := integral_add (iX.add (iq 0)) (iq m)
    have a₂ := integral_add iX (iq 0)
    simp only [Pi.add_apply] at a₁
    have a₃ := integral_add (integrable_const (μ := P) (1 : ℝ)) iSum
    have a₄ : ∫ ω, ∑ i ∈ Finset.Icc 1 J, I i ω ∂P ≤ 4 * (1 - Real.exp (-δ))⁻¹ := by
      rw [integral_finsetSum _ fun i _ => iI i]
      calc _ ≤ ∑ i ∈ Finset.Icc 1 J, 4 * Real.exp (-(δ * i)) := by
            refine Finset.sum_le_sum fun i hi => ?_
            refine le_trans (le_of_eq ?_) (pM hi)
            simp only [I]
            rw [integral_indicator (mM i)]
            simp
        _ ≤ _ := by
            rw [← Finset.mul_sum]
            exact mul_le_mul_of_nonneg_left (sum_exp_le hδ J) (by norm_num)
    have a₅ : ∫ ω, 2 * A * b t * (1 + ∑ i ∈ Finset.Icc 1 J, I i ω) ∂P ≤
        2 * A * b t * (1 + 4 * (1 - Real.exp (-δ))⁻¹) := by
      rw [integral_const_mul, a₃]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      simp only [integral_const, probReal_univ, one_smul]
      linarith
    refine a₁.trans_le ?_
    rw [a₂]
    linarith [eq' 0, eq' m]
  let S := (M J)ᶜ
  have hJJ : J ∈ Finset.Icc 1 J := Finset.mem_Icc.mpr ⟨hJ, le_rfl⟩
  have hSp : P.real Sᶜ ≤ ε ^ 2 := by
    simp only [S, compl_compl]
    exact (pM hJJ).trans hJε
  have routes : ∀ᵐ ω ∂P, ∀ (k : ℕ) (dir : Bool) (j : ℕ) (y : ℤ), ∃ q,
      Route (N ω) (marks full) 0 y (Ioc 0 (j * s k)) (chain (f k dir) (s k) (N ω) j y)
        (y + (chain (f k dir) (s k) (N ω) j y).sum) q ∨ k ∉ Finset.Icc 1 J := by
    rw [ae_all_iff]
    intro k
    rw [ae_all_iff]
    intro dir
    by_cases hk : k ∈ Finset.Icc 1 J
    · have hB : 0 < b (s k) := (hb.1 _ (by exact_mod_cast (sj hk).1)).1
      filter_upwards [chain_moves h (mul_nonneg hκ hB.le) (s k) dir] with ω hω j y
      obtain ⟨q, hq⟩ := hω j y
      exact ⟨q, .inl hq⟩
    · exact Eventually.of_forall fun ω j y => ⟨0, .inr hk⟩
  have key := bond_sum h hA hG t m (fun i => (short i).1) eF hsq (mM J).compl iE E0 hε hSp (by
    filter_upwards [good_ae h, routes] with ω hn hr hω
    obtain ⟨j, hj, hjM, hle⟩ := first_success (J := J) (fun j => ω ∈ M j) ⟨J, hJJ, hω⟩
    obtain ⟨s0, hs, hst, ejs⟩ := sj hj
    have s0R : (0 : ℝ) < s j := by exact_mod_cast s0
    have hBB : b (s j) ≤ b t := hb.2.2.1.monotoneOn s0R tR hst
    have hanti := hb.2.2.2.2 s0R tR hst
    have hsq' : b t ^ 2 ≤ j * b (s j) ^ 2 := by
      have e : (t : ℝ) = j * s j := by exact_mod_cast ejs.symm
      have j0 : (j : ℝ) ≠ 0 := by
        have := (Finset.mem_Icc.mp hj).1
        exact_mod_cast (by omega : j ≠ 0)
      have hanti : b t ^ 2 / t ≤ b (s j) ^ 2 / s j := hanti
      rw [div_le_iff₀ tR] at hanti
      calc _ ≤ _ := hanti
        _ = _ := by rw [e]; field_simp
    obtain ⟨x, H⟩ := hit_bound hn (f := f j) (by positivity : 0 ≤ c / 4) hA0.le ejs hBB hsq' hm
      (fun dir y => by
        obtain ⟨q, hq | hq⟩ := hr j dir j y
        · exact ⟨q, hq⟩
        · exact absurd hj hq) hjM
    refine ⟨x, fun F => (H F).trans ?_⟩
    have eI (i : ℕ) : (if ω ∈ M i then (1 : ℝ) else 0) = I i ω := by
      simp only [I, indicator_apply]
    simp only [eI] at hle
    have := mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ 2 * A * b t)
    simp only [E, q]
    linarith)
  refine key.trans ?_
  have a₁ : t * v - ∫ ω, flat (N ω) t 0 ∂P ≤ 2 * K * b t := by
    have i₁ : Integrable (fun ω => t * v - flat (N ω) t 0) P := (integrable_const _).sub (short 0).1
    have a := integral_mono i₁ (iS 0) fun ω => le_max_left _ _
    have e := integral_sub (integrable_const (μ := P) ((t : ℝ) * v)) (short 0).1
    simp only [integral_const, probReal_univ, one_smul] at e
    exact e.symm.trans_le (a.trans (short 0).2)
  linarith [mE]

end Fixed

/-- The numerical conditions hold at all large times. -/
lemma large_time {g b : ℝ → ℝ} (hb : AnchorInverse g b) {c δ t₀ : ℝ} (_hc : 0 < c) (hδ : 0 < δ)
    (ht₀ : 0 < t₀) : ∃ T : ℝ, 1 ≤ T ∧ ∀ t : ℝ, T ≤ t → 8 / c ≤ b t ^ 2 ∧ 2 / t ^ 2 ≤ 1 / b t ∧
      ∃ J : ℕ, 1 ≤ J ∧ t₀ * J ≤ t ∧ 4 * Real.exp (-(δ * J)) ≤ (2 / t ^ 2) ^ 2 := by
  have hlog := Real.isLittleO_log_id_atTop.def (show 0 < δ / (8 * t₀) by positivity)
  obtain ⟨T₁, h₁⟩ := eventually_atTop.1 hlog
  obtain ⟨T₂, h₂⟩ := eventually_atTop.1 (tendsto_atTop.1 hb.2.2.2.1 (max 1 (8 / c)))
  refine ⟨max 2 (max T₁ (max T₂ (max (4 * t₀) (4 * b 1 ^ 2)))),
    le_trans (by norm_num) (le_max_left _ _), fun t ht => ?_⟩
  simp only [max_le_iff] at ht
  obtain ⟨t2, tT₁, tT₂, tt₀, tb⟩ := ht
  have t0 : 0 < t := by linarith
  have hB := max_le_iff.mp (h₂ t tT₂)
  have B0 : 0 < b t := by linarith [hB.1]
  have hL := h₁ t tT₁
  have l0 : 0 < Real.log t := Real.log_pos (by linarith)
  rw [Real.norm_eq_abs, abs_of_pos l0, id, Real.norm_eq_abs, abs_of_pos t0] at hL
  refine ⟨by nlinarith [hB.1, hB.2], ?_, ⌈4 / δ * Real.log t⌉₊, ?_, ?_, ?_⟩
  · have ha : b t ^ 2 / t ≤ b 1 ^ 2 / 1 :=
      hb.2.2.2.2 (show (0 : ℝ) < 1 by norm_num) t0 (by linarith : (1 : ℝ) ≤ t)
    rw [div_one, div_le_iff₀ t0] at ha
    have h₃ : 2 * b t ≤ t ^ 2 := by
      refine le_of_sq_le_sq ?_ (by positivity)
      have : t ≤ t ^ 2 := by nlinarith
      calc (2 * b t) ^ 2 = 4 * b t ^ 2 := by ring
        _ ≤ 4 * (b 1 ^ 2 * t) := by linarith
        _ = 4 * b 1 ^ 2 * t := by ring
        _ ≤ t * t := mul_le_mul_of_nonneg_right tb t0.le
        _ ≤ (t ^ 2) ^ 2 := by nlinarith
    rw [div_le_div_iff₀ (by positivity) B0]
    linarith
  · exact Nat.one_le_ceil_iff.mpr (by positivity)
  · have h₃ := (Nat.ceil_lt_add_one (by positivity : 0 ≤ 4 / δ * Real.log t)).le
    have h₄ : 4 / δ * Real.log t ≤ t / (2 * t₀) := by
      calc _ ≤ 4 / δ * (δ / (8 * t₀) * t) := mul_le_mul_of_nonneg_left hL (by positivity)
        _ = _ := by field_simp; norm_num
    calc t₀ * _ ≤ t₀ * (t / (2 * t₀) + 1) := mul_le_mul_of_nonneg_left (by linarith) ht₀.le
      _ = t / 2 + t₀ := by field_simp
      _ ≤ t := by linarith
  · have h₃ := Nat.le_ceil (4 / δ * Real.log t)
    have h₄ : 4 * Real.log t ≤ δ * (⌈4 / δ * Real.log t⌉₊ : ℝ) := by
      calc 4 * Real.log t = δ * (4 / δ * Real.log t) := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left h₃ hδ.le
    have h₅ : Real.exp (-(4 * Real.log t)) = (t ^ 4)⁻¹ := by
      rw [Real.exp_neg, show 4 * Real.log t = ((4 : ℕ) : ℝ) * Real.log t by norm_num,
        Real.exp_natCast_mul, Real.exp_log t0]
    calc _ ≤ 4 * Real.exp (-(4 * Real.log t)) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by norm_num)
      _ = _ := by rw [h₅]; field_simp; norm_num

/-- The last line of E:sh-variance-3. -/
theorem gradient_bound (hL : AnchorLaws.{u}) (hM : AnchorMoments.{u}) {g b : ℝ → ℝ}
    (hS : Speed.{u} g) (hb : AnchorInverse g b) {ν : Measure (Profile ℝ)}
    (hA : AnchorAttains.{u} 0 ν) (hG : AnchorGain.{u} (g 0) ν) (hP : CommonPast.{u} 0 ν)
    {C c t₀ κ : ℝ} (hC : 0 < C) (hc : 0 < c) (ht₀ : 0 < t₀) (hκ : 0 ≤ κ)
    (hT : ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : Ω → Counts), Clocks P N → AnchorInverseTails P N (g 0) b C c t₀)
    (hch : AnchorChosenPaths.{u} (fun t dir p => pick (κ * b t) t dir p.1) (g 0) b C c t₀) :
    ∃ C' t₁ : ℝ, 0 < C' ∧ 0 < t₁ ∧
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (N : Ω → Counts), Clocks P N → AnchorGradientBound P N ν b C' t₁ := by
  have := hA.1
  obtain ⟨δ, A, hδ, hA0, hchain⟩ := chain_tails.{u} hC hc
  obtain ⟨T₁, hsq⟩ := bond_square hA hP
  obtain ⟨T₂, hT₂, large⟩ := large_time hb hc hδ ht₀
  set D := 20 * (1 + 2 * C / c ^ 2) + 8 * A * (1 + 4 * (1 - Real.exp (-δ))⁻¹)
  have D0 : 0 < D := by
    have r1 : Real.exp (-δ) < 1 := (Real.exp_lt_exp.mpr (by linarith)).trans_eq Real.exp_zero
    have : 0 < (1 - Real.exp (-δ))⁻¹ := inv_pos.mpr (by linarith)
    positivity
  refine ⟨8 * D / c + 1, max T₁ T₂, by positivity, lt_max_of_lt_right (by linarith), ?_⟩
  intro Ω _ P _ N h t ht
  have h₁ : T₁ ≤ t := by exact_mod_cast (le_max_left _ _).trans ht
  have h₂ : T₂ ≤ (t : ℝ) := (le_max_right _ _).trans ht
  have tR : (0 : ℝ) < t := by linarith
  have B0 : 0 < b t := (hb.1 t tR).1
  obtain ⟨n₁, n₂, J, hJ, hJt, hJε⟩ := large t h₂
  have sq := hsq Ω P N h t h₁
  set m := ⌊c / 4 * b t ^ 2⌋₊
  have m₁ : (m : ℝ) ≤ c / 4 * b t ^ 2 := Nat.floor_le (by positivity)
  have m₂ : c / 8 * b t ^ 2 ≤ m := by
    have := (Nat.lt_floor_add_one (c / 4 * b t ^ 2)).le
    have : 1 ≤ c / 8 * b t ^ 2 := by
      rw [div_le_iff₀ hc] at n₁
      linarith
    linarith
  have m0 : (0 : ℝ) < m := lt_of_lt_of_le (by positivity) m₂
  have H := bound_at (m := m) (ε := 2 / (t : ℝ) ^ 2) hL hM hS hb hA hG h hC hc hκ
    (hT Ω P N h) hch hδ hA0
    (fun f s e v B hB he S j y => hchain Ω P N f s e v B h hB he S j y)
    (by exact_mod_cast tR) hJ hJt ht₀ sq (by linarith) (by positivity) hJε
  have e (z : Profile ℝ × Ω) : |_root_.TetrominoDeposition.Speed.grad
      (run 1 (N z.2) full 0 z.1 t) 0 - anchorBond N t 0 0 z.2| = |bond t 0 (z.1, N z.2)| :=
    congrArg _ (bond_eq t z)
  simp only [e]
  refine ⟨(sq 0).1.abs, ?_⟩
  set X := ∫ z, |bond t 0 (z.1, N z.2)| ∂ν.prod P
  have H₁ : X ≤ D * b t / m + 2 / (t : ℝ) ^ 2 := by
    rw [← sub_le_iff_le_add, le_div_iff₀ m0]
    linarith
  have H₂ : D * b t / m ≤ 8 * D / c / b t := by
    rw [div_le_div_iff₀ m0 B0]
    calc D * b t * b t = 8 * D / c * (c / 8 * b t ^ 2) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left m₂ (by positivity)
  rw [add_div]
  linarith

end TetrominoDeposition.Sh.InverseScale
