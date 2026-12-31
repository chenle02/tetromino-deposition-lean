/-
Le Chen. Proof of E:mix-41, `UniformMotion`, from the scale, the
displacement and the ratio of the scales.
-/
module

public import TetrominoDeposition.Mix.PathMotionProof
import TetrominoDeposition.Mix.PathCuts
import TetrominoDeposition.Cell.PhysicalModulusCuts
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace TetrominoDeposition.Mix.PathMotion

open Ages Graphical Cell
open Ages (Diagram)
open Cell.PhysicalModulus (modOrdCut_of_route modOrdCut_at_right)

lemma motionBound_nonneg {K : ℝ} (hK : 0 ≤ K) : 0 ≤ motionBound K := by
  have h₁ : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have h₂ : 0 ≤ Real.log (32 * K + 1) := Real.log_nonneg (le_add_of_nonneg_left (by positivity))
  unfold motionBound
  positivity

variable {S : Type*} [MeasurableSpace S] (X : Diagram S)

/-- The physical time of a sticky age that is α c after the age e. -/
lemma physical_cut {e : ℝ} (he : 0 ≤ e) (c : Time) :
    X.physical (e + X.α * c) = X.physical e + c := by
  rw [X.physical_add he (show 0 ≤ (X.α : ℝ) * (c : ℝ) from mul_nonneg X.pos.le c.2)]
  congr 1
  rw [Diagram.physical, mul_div_cancel_left₀ _ X.pos.ne', Real.toNNReal_coe]

lemma sticky_physical {t : ℝ} (ht : 0 ≤ t) : (X.α : ℝ) * X.physical t = t := by
  rw [Diagram.physical, Real.coe_toNNReal _ (div_nonneg ht X.pos.le),
    mul_div_cancel₀ _ X.pos.ne']

/-- The value of E:mix-41 at two cuts. -/
def motionValue (t A a U : ℝ) : Value := fun c₁ c₂ p' p _ q =>
  pathValue X t A q +
    1 / (64 * U) * (|(p':ℝ) - p| / (A ^ 2 * ((X.α * c₂ - X.α * c₁ + 1/2) / t) ^ a))

lemma motionValue_mono {t A a U : ℝ} (hA : 0 ≤ A) (c₁ c₂ : Time) (p' p y : ℤ) :
    Monotone (motionValue X t A a U c₁ c₂ p' p y) := by
  intro q r hqr
  have h : X.d * (q:ℝ) ≤ X.d * r := mul_le_mul_of_nonneg_left (by exact_mod_cast hqr) X.d_pos.le
  unfold motionValue pathValue
  gcongr

variable {X}

/-- On a point where all tests hold, the record is below the level of the tests. -/
lemma not_over {ω : S} {e t z n H W a U : ℝ} {J : ℕ} {B : ℕ → ℝ} {Q : Set Time}
    (T : Tests X ω e t z n H W (2 ^ (-a)) J B) (ha : 0 < a) (ha4 : a ≤ 1/4) (hU : 1 ≤ U)
    (hJ : t / 2 ^ J ≤ U) (ht : 1 ≤ t) {h : ℝ}
    (hh : motionBound (partBound (H + W) (2 ^ (-a))) * (n + 1) ≤ h) :
    slabRecord X e t ω ∉ Over Q (X.physical t) z (B 0 ^ 2) (motionValue X t (B 0) a U) h := by
  intro hr
  have ht0 : 0 ≤ t := by linarith
  unfold slabRecord at hr
  rw [X.physical_add T.start ht0] at hr
  obtain ⟨c₁, c₂, h₁₂, h₂, x, p', p, y, q₁, q₂, q₃, l₁, l₂, l₃, hy, hF, r₁, r₂, r₃⟩ :=
    path_of_over T.good hr
  have hα := X.pos.le
  have hc₂ : (X.α : ℝ) * c₂ ≤ t := by
    rw [← sticky_physical X ht0]
    exact mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.2 h₂) hα
  have hm := motion_cut T ha ha4 hU hJ ht (s := X.α * c₁) (r := X.α * c₂)
    (mul_nonneg hα c₁.2) (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.2 h₁₂) hα) hc₂ hy
    (l₁ := l₁) (l₂ := l₂) (l₃ := l₃) (x := x) (p' := p') (p := p) (q₁ := q₁) (q₂ := q₂) (q₃ := q₃)
    (by unfold runs; rwa [physical_cut X T.start])
    (by unfold runs; rwa [physical_cut X T.start, physical_cut X T.start])
    (by unfold runs; rwa [physical_cut X T.start, X.physical_add T.start ht0])
  exact absurd (hF.trans_le (hm.trans hh)) (lt_irrefl _)

/-- A record below the level h bounds the motion between any two ages of any path, on both layers.
Cuts within a quarter of a unit cost one half in the length of the part. -/
lemma motion_of_record {ω : S} {e t z a U A h : ℝ} {Q : Set Time} (hg : good (X.N ω))
    (he : 0 ≤ e) (ht : 1 ≤ t) (ha : 0 < a) (hU : 1 ≤ U) (hA : 0 < A) (hD : X.physical t ∈ Q)
    (hQ : ∀ a b : Time, a < b → ∃ c ∈ Q, a < c ∧ c < b)
    (hr : slabRecord X e t ω ∉ Over Q (X.physical t) z (A ^ 2) (motionValue X t A a U) h)
    {cs : List ℤ} {x y q : ℤ} (hy : |(y:ℝ) - z| ≤ A ^ 2) {l l' : ℝ} (hl : 0 ≤ l) (hll : l ≤ l')
    (hl' : l' ≤ t) {b b' : Bool} {p p' : ℤ} (hp : siteOn X e t ω cs x y q l b p)
    (hp' : siteOn X e t ω cs x y q l' b' p') :
    pathValue X t A q + 1 / (64 * U) * (|(p':ℝ) - p| / (A ^ 2 * ((l' - l + 1) / t) ^ a)) ≤ h := by
  have ht0 : 0 < t := by linarith
  have hα := X.pos
  have hα1 : (X.α : ℝ) ≤ 1 := X.α.property.2
  have hend := X.physical_add he ht0.le
  have hcut : ∀ {k : ℝ}, k ≤ t → X.physical (e + t - k) = X.physical e + X.physical (t - k) :=
    fun {k} hk => by rw [add_sub_assoc, X.physical_add he (sub_nonneg.2 hk)]
  have hle : ∀ {k : ℝ}, 0 ≤ k → X.physical (t - k) ≤ X.physical t := fun {k} hk =>
    physical_mono X (by linarith)
  unfold siteOn at hp hp'
  rw [hend, hcut (hll.trans hl')] at hp
  rw [hend, hcut hl'] at hp'
  have hε : (0:Time) < 1/4 := by norm_num
  obtain ⟨c, hc, c₁, c₂, c₃, o⟩ := cut_near hD hQ (hle hl) hp hε
  obtain ⟨c', hc', c₁', c₂', c₃', o'⟩ := cut_near hD hQ (hle (hl.trans hll)) hp' hε
  -- the same bounds on the sticky clock
  have real : ∀ {u v : Time} {k : ℝ}, k ≤ t → u ≤ v + 1/4 → v ≤ u + 1/4 → u = X.physical (t - k) →
      |(X.α : ℝ) * v - (t - k)| ≤ 1/4 := by
    intro u v k hk h₁ h₂ hu
    have hs := sticky_physical X (sub_nonneg.2 hk)
    rw [← hu] at hs
    have h₁' : (u:ℝ) ≤ v + 1/4 := by exact_mod_cast h₁
    have h₂' : (v:ℝ) ≤ u + 1/4 := by exact_mod_cast h₂
    rw [← hs, abs_le]
    constructor <;> nlinarith
  have s := abs_le.1 (real (hll.trans hl') c₃ c₂ rfl)
  have s' := abs_le.1 (real hl' c₃' c₂' rfl)
  -- two ordinary cuts, in either order
  have core : ∀ {u v : Time} {i j : ℤ}, u ∈ Q → v ∈ Q → u ≤ v → v ≤ X.physical t →
      modOrdCut (X.N ω) (marks (X.B ω)) (X.physical e) (X.physical e + X.physical t) cs x y q
        (X.physical e + u) i →
      modOrdCut (X.N ω) (marks (X.B ω)) (X.physical e) (X.physical e + X.physical t) cs x y q
        (X.physical e + v) j → motionValue X t A a U u v i j y q ≤ h := by
    intro u v i j hu hv huv hvt hi hj
    by_contra hF
    obtain ⟨l₁, l₂, l₃, q₁, q₂, q₃, rfl, r₁, r₂, r₃⟩ :=
      three_cut le_self_add (add_le_add_right huv _) (add_le_add_right hvt _) hi hj
    apply hr
    unfold slabRecord
    rw [hend]
    exact over_of_path hg (motionValue_mono X hA.le u v) hu hv huv hvt hy (not_le.1 hF) r₁ r₂ r₃
  have price : ∀ {k v : ℝ}, 0 ≤ k → k ≤ l' - l + 1/2 → 0 ≤ v →
      1 / (64 * U) * (v / (A ^ 2 * ((l' - l + 1) / t) ^ a)) ≤
        1 / (64 * U) * (v / (A ^ 2 * ((k + 1/2) / t) ^ a)) := by
    intro k v hk hkl hv
    have h₁ : ((k + 1/2) / t) ^ a ≤ ((l' - l + 1) / t) ^ a :=
      Real.rpow_le_rpow (by positivity) (div_le_div_of_nonneg_right (by linarith) ht0.le) ha.le
    have h₂ : 0 < ((k + 1/2) / t) ^ a := by positivity
    gcongr
  rcases le_total c' c with hcc | hcc
  · have h₁ := core hc' hc hcc c₁ o' o
    have hk : (0:ℝ) ≤ X.α * c - X.α * c' := sub_nonneg.2
      (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.2 hcc) hα.le)
    have h₂ := price hk (by linarith) (abs_nonneg ((p':ℝ) - p))
    unfold motionValue at h₁
    linarith
  · have h₁ := core hc hc' hcc c₁' o o'
    have hk : (0:ℝ) ≤ X.α * c' - X.α * c := sub_nonneg.2
      (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.2 hcc) hα.le)
    have h₂ := price hk (by linarith) (abs_nonneg ((p':ℝ) - p))
    unfold motionValue at h₁
    rw [abs_sub_comm (p:ℝ) p'] at h₁
    linarith

/-- **E:mix-41.** -/
theorem uniform_motion.{v} (hS : UniformScale.{v}) (hD : UniformDisplacement.{v})
    (hR : UniformScaleRatio.{v}) : UniformMotion.{v} := by
  obtain ⟨a, U, H, W, C, ha, ha4, hU, hH, hW, hC, hall⟩ := all_tests hS hD hR
  set K := motionBound (partBound (H + W) (2 ^ (-a))) + 1 with hKd
  have hK₀ : 0 ≤ motionBound (partBound (H + W) (2 ^ (-a))) :=
    motionBound_nonneg (partBound_nonneg (add_nonneg hH hW) (by positivity))
  have hK : 0 < K := by linarith
  refine ⟨a, 1 / (128 * U), (C * Real.exp 2 + 1) * Real.exp 2, 2 / K, U, ha, ha4, by positivity,
    by positivity, by positivity, hU, ?_⟩
  intro S _ X t A ht hA e z he
  have := X.prob
  obtain ⟨J, B, rfl, hJ, hE⟩ := hall S X t A ht hA
  have ht1 := hU.trans ht
  have hB : 0 < B 0 := one_pos.trans_le hA.1
  obtain ⟨Q₀, hQc, hQd⟩ := TopologicalSpace.exists_countable_dense Time
  let Q := insert (X.physical t) Q₀
  have hQ : ∀ a b : Time, a < b → ∃ c ∈ Q, a < c ∧ c < b := fun a b hab => by
    obtain ⟨c, hc, h⟩ := hQd.exists_between hab
    exact ⟨c, .inr hc, h⟩
  obtain ⟨G, hG, hG0, hGt, hGa⟩ := reader (P := X.law) (R := slabRecord X e t) (s := 2)
    (C := C * Real.exp 2 + 1) hK two_pos
    (Over Q (X.physical t) z (B 0 ^ 2) (motionValue X t (B 0) a U))
    (over_meas (hQc.insert _) _ _ _ _) (fun k => by
      rcases k with _ | k
      · refine measureReal_le_one.trans ?_
        simp only [Nat.cast_zero, mul_zero, neg_zero, Real.exp_zero, mul_one]
        exact le_add_of_nonneg_left (by positivity)
      · obtain ⟨E, hEp, hEa⟩ := hE e z k he (Nat.cast_nonneg k)
        have hle : X.law {ω | slabRecord X e t ω ∈ Over Q (X.physical t) z (B 0 ^ 2)
            (motionValue X t (B 0) a U) (K * (k + 1 : ℕ))} ≤ X.law E := by
          refine measure_mono_ae ?_
          filter_upwards [hEa] with ω hω hr
          by_contra hn
          refine not_over (hω hn) ha ha4 hU hJ ht1 ?_ hr
          push_cast
          gcongr
          linarith
        refine (ENNReal.toReal_mono (measure_ne_top _ _) hle).trans (hEp.trans ?_)
        have he2 : Real.exp (-(2 * (k:ℝ))) = Real.exp 2 * Real.exp (-(2 * ((k + 1 : ℕ):ℝ))) := by
          rw [← Real.exp_add]
          congr 1
          push_cast
          ring
        rw [he2]
        have := Real.exp_pos (-(2 * ((k + 1 : ℕ):ℝ)))
        nlinarith)
  refine ⟨G, hG, fun ω => hG0 _, hGt, ?_⟩
  filter_upwards [hGa, search_event X.clocks.1] with ω hω hg cs x y q hpath hy
  have hm : ∀ l l' : ℝ, 0 ≤ l → l ≤ l' → l' ≤ t → ∀ (b b' : Bool) (p p' : ℤ),
      siteOn X e t ω cs x y q l b p → siteOn X e t ω cs x y q l' b' p' →
        pathValue X t (B 0) q +
          1 / (64 * U) * (|(p':ℝ) - p| / (B 0 ^ 2 * ((l' - l + 1) / t) ^ a)) ≤
            G (slabRecord X e t ω) := fun l l' hl hll hl' b b' p p' hp hp' =>
    motion_of_record hg.1 he ht1 ha hU hB (mem_insert _ _) hQ hω hy hl hll hl' hp hp'
  have ht0 : 0 < t := by linarith
  have h64 : 1 / (128 * U) = 1 / (64 * U) / 2 := by field_simp; ring
  constructor
  · intro l hl b p hp
    -- the first site is the site at the age zero
    have h0 : siteOn X e t ω cs x y q 0 false y := by
      unfold siteOn
      rw [sub_zero]
      obtain ⟨p₀, hp₀⟩ := modOrdCut_of_route (physical_mono X (by linarith)) le_rfl hpath
      obtain rfl := modOrdCut_at_right hp₀
      exact hp₀
    have h := hm 0 l le_rfl hl.1 hl.2 false b y p h0 hp
    have h₁ : ((l - 0 + 1) / t) ^ a ≤ 2 := by
      have h₂ : (l - 0 + 1) / t ≤ 2 := (div_le_iff₀ ht0).2 (by linarith [hl.2])
      calc ((l - 0 + 1) / t) ^ a ≤ 2 ^ a :=
            Real.rpow_le_rpow (div_nonneg (by linarith [hl.1]) ht0.le) h₂ ha.le
        _ ≤ 2 ^ (1:ℝ) := Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
        _ = 2 := Real.rpow_one 2
    have h₃ : 0 < ((l - 0 + 1) / t) ^ a :=
      Real.rpow_pos_of_pos (div_pos (by linarith [hl.1]) ht0) a
    have h₄ : 1 / (128 * U) * (|(p:ℝ) - y| / B 0 ^ 2) ≤
        1 / (64 * U) * (|(p:ℝ) - y| / (B 0 ^ 2 * ((l - 0 + 1) / t) ^ a)) := by
      rw [h64, div_mul_eq_mul_div, mul_div_assoc, div_div]
      gcongr
    linarith
  · intro l l' hl hll hl' b b' p p' hp hp'
    refine le_trans ?_ (hm l l' hl hll hl' b b' p p' hp hp')
    have h₃ : 0 < ((l' - l + 1) / t) ^ a := by
      have : 0 < l' - l + 1 := by linarith
      positivity
    have h₄ : 1 / (128 * U) ≤ 1 / (64 * U) := by
      rw [h64]
      exact half_le_self (by positivity)
    gcongr

end TetrominoDeposition.Mix.PathMotion
