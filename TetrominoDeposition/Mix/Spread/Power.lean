/-
Le Chen. L:mix-a52 with constants common to all fractions, unit C10 of plan (c). The units of
a diagram and the sizes at one cut. Ported from `Shells/Diameter` (the modules `Power*` and
`Mesh*`) with the units of space and of cost apart. Book, Chapter 19.
-/
module

public import TetrominoDeposition.Shells.Diameter.PowerCount
public import TetrominoDeposition.Shells.Diameter.MeshCount
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Mix.Spread

open Cell (AxisZ)
open Shells Shells.Diameter
open Shells.Variables (Scales)

universe u

/-- The units of one diagram as functions of the duration: W counts sites and B counts launches.
W is a multiple of the square of B, and the multiple depends on the fraction. E holds the exponents
and the factor of the comparison between durations, which are common to all fractions; no other
field of E is used; v only witnesses that E is a scale. The comparison holds from the duration
t₀ on. -/
structure Spans where
  W : ℝ → ℝ
  B : ℝ → ℝ
  t₀ : ℝ
  E : Scales
  v : ℝ → ℝ

structure Spans.Good (S : Spans) : Prop where
  exps : S.E.Physical S.v
  t₀_pos : 0 < S.t₀
  pos : ∀ t, 0 < t → 0 < S.B t
  mono : MonotoneOn S.B (Ioi 0)
  square : ∃ c, 0 < c ∧ ∀ t, S.W t = c * S.B t ^ 2
  ratios : ∀ s t, S.t₀ ≤ s → s ≤ t →
    (t/s)^S.E.a / S.E.R ≤ S.B t / S.B s ∧ S.B t / S.B s ≤ S.E.R * (t/s)^S.E.b ∧
      S.B t / S.B s ≤ Real.sqrt (t/s)

/-- Exponents 0 < a < b < 1/2 and a factor R ≥ 1 occur in a scale that satisfies all the relations
of the one-fraction proof, so the lemmas there that use only the exponents apply. -/
lemma exists_exps {a b R : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < 1/2) (hR : 1 ≤ R) :
    ∃ E : Scales, E.a = a ∧ E.b = b ∧ E.R = R ∧ ∃ v, E.Physical v := by
  have hb0 := ha.trans hab
  have hc : 0 < (1-b)/b := div_pos (by linarith) hb0
  refine ⟨⟨fun t => t^b,1,a,b,R⟩,rfl,rfl,rfl,fun p => p^((1-b)/b),le_rfl,ha,hab,hb,hR,
    fun t ht => Real.rpow_pos_of_pos ht _,fun t ht => ?_,?_,?_,fun s t hs ht => ?_⟩
  · change t*((1/t^b)^((1-b)/b) - 0^((1-b)/b)) = t^b
    rw [Real.zero_rpow hc.ne',sub_zero,one_div,← Real.rpow_neg ht.le,← Real.rpow_mul ht.le]
    nth_rw 1 [← Real.rpow_one t]
    rw [← Real.rpow_add ht]
    congr 1
    field_simp
    ring
  · exact fun x hx y _ h => Real.rpow_le_rpow (le_of_lt hx) h hb0.le
  · exact fun x hx => (Real.continuousAt_rpow_const x b (.inl (ne_of_gt hx))).continuousWithinAt
  · have hs0 : (0:ℝ) < s := zero_lt_one.trans_le hs
    have h1 : 1 ≤ t/s := (one_le_div hs0).2 ht
    have h0 := zero_le_one.trans h1
    change (t/s)^a/R ≤ t^b/s^b ∧ t^b/s^b ≤ R*(t/s)^b ∧ t^b/s^b ≤ Real.sqrt (t/s)
    rw [← Real.div_rpow (hs0.le.trans ht) hs0.le]
    refine ⟨(div_le_self (Real.rpow_nonneg h0 _) hR).trans
      (Real.rpow_le_rpow_of_exponent_le h1 hab.le),
      le_mul_of_one_le_left (Real.rpow_nonneg h0 _) hR,?_⟩
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le h1 hb.le

variable {S : Spans} {M d D s t T α x e : ℝ}

lemma power_width_pos (h : S.Good) (ht : 0 < t) : 0 < S.W t := by
  obtain ⟨c,hc,hw⟩ := h.square
  rw [hw]
  exact mul_pos hc (pow_pos (h.pos t ht) 2)

lemma width_ratio (h : S.Good) (hs : 0 < s) : S.W t / S.W s = (S.B t / S.B s)^2 := by
  obtain ⟨c,hc,hw⟩ := h.square
  have h1 := (h.pos s hs).ne'
  rw [hw,hw,div_pow,mul_div_mul_left _ _ hc.ne']

lemma power_width_mono (h : S.Good) (hs : 0 < s) (ht : s ≤ t) : S.W s ≤ S.W t := by
  obtain ⟨c,hc,hw⟩ := h.square
  rw [hw,hw]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (h.pos s hs).le (h.mono hs (hs.trans_le ht) ht) 2) hc.le

lemma power_width_linear (h : S.Good) (hs : S.t₀ ≤ s) (ht : s ≤ t) :
    S.W t ≤ t/s*S.W s := by
  have hs₀ := h.t₀_pos.trans_le hs
  have ht₀ := hs₀.trans_le ht
  have hu := pow_le_pow_left₀ (div_pos (h.pos t ht₀) (h.pos s hs₀)).le
    (h.ratios s t hs ht).2.2 2
  rw [← width_ratio h hs₀,Real.sq_sqrt (div_pos ht₀ hs₀).le] at hu
  exact (div_le_iff₀ (power_width_pos h hs₀)).mp hu

lemma power_width_strict (h : S.Good) (ht : S.t₀ ≤ t) {m : ℝ} (hm : 1 ≤ m) :
    S.W (m*t) ≤ S.E.R^2*m^(2*S.E.b)*S.W t := by
  have ht₀ := h.t₀_pos.trans_le ht
  have hu := le_mul_of_one_le_left ht₀.le hm
  have hs := (h.ratios t (m*t) ht hu).2.1
  rw [mul_div_cancel_right₀ _ ht₀.ne'] at hs
  have hp := pow_le_pow_left₀ (div_pos (h.pos _ (ht₀.trans_le hu)) (h.pos t ht₀)).le hs 2
  rw [← width_ratio h ht₀,mul_pow,← Real.rpow_two (m^S.E.b),← Real.rpow_mul (zero_le_one.trans hm),
    mul_comm S.E.b] at hp
  exact (div_le_iff₀ (power_width_pos h ht₀)).mp hp

lemma panel_start (hr : PowerReady S.E M d D) (h : S.Good) (hs : S.t₀ ≤ s) :
    s ≤ panelLength M d s ∧ 4*S.B s ≤ S.B (panelLength M d s) := by
  have hs₀ := h.t₀_pos.trans_le hs
  have hl : s ≤ panelLength M d s :=
    le_mul_of_one_le_right hs₀.le (one_le_two.trans hr.panels)
  have hp := (h.ratios s _ hs hl).1
  rw [panelLength,mul_div_cancel_left₀ _ hs₀.ne'] at hp
  exact ⟨hl,(le_div_iff₀ (h.pos s hs₀)).mp
    (((le_div_iff₀ (zero_lt_one.trans_le h.exps.R_ge)).mpr hr.gain).trans hp)⟩

def radius (S : Spans) (M d s : ℝ) :=
  M^(xi S.E d)*S.W (numPanels M d * panelLength M d s)

/-- The same large-M threshold works at every small scale s above the physical cutoff. -/
structure PowerBounds (S : Spans) (M d s D : ℝ) : Prop where
  one : 1 ≤ numPanels M d
  large : M^(d/6)/2 ≤ (numPanels M d:ℝ)
  long : s ≤ panelLength M d s
  span : numPanels M d * panelLength M d s ≤ s*M/2
  wide : 2*D*S.W (panelLength M d s) ≤ radius S M d s
  small : 6*radius S M d s ≤ M^d*S.W s
  range_le : M^(eta S.E d)*S.W (numPanels M d * panelLength M d s) ≤ radius S M d s
  cost_le : M^(eta S.E d)*S.B (numPanels M d * panelLength M d s) ≤
    numPanels M d*S.B (panelLength M d s)
  slack : 4*S.B s ≤ S.B (panelLength M d s)
  count : 8*(numPanels M d:ℝ)*radius S M d s/S.W (panelLength M d s) ≤ M^2
  tail : M^(cutExponent S.E d)*(8*(numPanels M d:ℝ)*radius S M d s/S.W (panelLength M d s)) ≤
    ((numPanels M d:ℝ)*M^(-cutExponent S.E d))^2

lemma small_radius (hr : PowerReady S.E M d D) (h : S.Good) (hs : S.t₀ ≤ s) :
    6*radius S M d s ≤ M^d*S.W s := by
  have hs₀ := h.t₀_pos.trans_le hs
  have ht := (panel_start hr h hs).1
  have hm : 1 ≤ (numPanels M d:ℝ) := by exact_mod_cast hr.panel_count.1
  have hu := ht.trans (le_mul_of_one_le_left (hs₀.trans_le ht).le hm)
  have he := (div_le_iff₀' hs₀).mpr (hr.group_span hs₀)
  have hw := (power_width_linear h hs hu).trans
    (mul_le_mul_of_nonneg_right he (power_width_pos h hs₀).le)
  have hM := zero_lt_one.trans_le hr.base
  unfold radius
  rw [← mul_assoc]
  refine (mul_le_mul_of_nonneg_left hw (by positivity)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hr.geometry (power_width_pos h hs₀).le

lemma cover_radius (hr : PowerReady S.E M d D) (h : S.Good)
    (hd : 0 < d) (hs : S.t₀ ≤ s) :
    2*D*S.W (panelLength M d s) ≤ radius S M d s ∧
    M^(eta S.E d)*S.W (numPanels M d * panelLength M d s) ≤ radius S M d s := by
  have ht₀ := (h.t₀_pos.trans_le hs).trans_le (panel_start hr h hs).1
  have hm : 1 ≤ (numPanels M d:ℝ) := by exact_mod_cast hr.panel_count.1
  have hu := le_mul_of_one_le_left ht₀.le hm
  have hη : eta S.E d ≤ xi S.E d := (min_le_left _ _).trans (half_le_self (power_xi h.exps hd).1.le)
  exact ⟨mul_le_mul hr.width (power_width_mono h ht₀ hu) (power_width_pos h ht₀).le
      (Real.rpow_nonneg (zero_le_one.trans hr.base) _),
    mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hr.base hη)
      (power_width_pos h (ht₀.trans_le hu)).le⟩

lemma noise_radius (hr : PowerReady S.E M d D) (h : S.Good) (hs : S.t₀ ≤ s) :
    8*M^(3*cutExponent S.E d)*radius S M d s ≤ numPanels M d*S.W (panelLength M d s) := by
  have hM := zero_lt_one.trans_le hr.base
  have ht := hs.trans (panel_start hr h hs).1
  have ht₀ := h.t₀_pos.trans_le ht
  have hm : 1 ≤ (numPanels M d:ℝ) := by exact_mod_cast hr.panel_count.1
  have hw := power_width_strict h ht hm
  unfold radius
  rw [← mul_assoc]
  refine (mul_le_mul_of_nonneg_left hw (by positivity)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hr.noise_scale h.exps) (power_width_pos h ht₀).le

lemma power_cost {t m η M : ℝ} (h : S.Good) (ht : 0 < t)
    (hm : 1 ≤ m) (hM : 1 ≤ M) (hu : M^η*S.W (m*t) ≤ m*S.W t) :
    M^η*S.B (m*t) ≤ m*S.B t := by
  have hmt := le_mul_of_one_le_left ht.le hm
  have hh := h.mono ht (ht.trans_le hmt) hmt
  have hp := (h.pos t ht).trans_le hh
  have hM₀ := zero_le_one.trans hM
  apply le_of_mul_le_mul_right _ (h.pos t ht)
  obtain ⟨c,hc,hw⟩ := h.square
  rw [hw,hw,mul_left_comm,mul_left_comm m] at hu
  replace hu := le_of_mul_le_mul_left hu hc
  linarith only [hu,mul_le_mul_of_nonneg_left hh (mul_nonneg (Real.rpow_nonneg hM₀ η) hp.le)]

/-- The size M depends on the exponents only, not on the diagram or the small duration s. -/
lemma power_bounds (h : S.Good) (hd : d ∈ Ioo (0:ℝ) (min S.E.a (1/4)))
    (hD : 1 ≤ D) (hr : PowerReady S.E M d D) (hs : S.t₀ ≤ s) : PowerBounds S M d s D := by
  have hs₀ := h.t₀_pos.trans_le hs
  obtain ⟨ho,hl,hu⟩ := hr.panel_count
  obtain ⟨ht,hgain⟩ := panel_start hr h hs
  obtain ⟨hw,hR⟩ := cover_radius hr h hd.1 hs
  have ht₀ := hs₀.trans_le ht
  have hW := power_width_pos h ht₀
  have hm : 1 ≤ (numPanels M d:ℝ) := by exact_mod_cast ho
  have hm' := hu.trans (Real.rpow_le_self_of_one_le hr.base
    (by linarith only [hd.2.trans_le (min_le_right _ _)]))
  have hp := (mul_pos (mul_pos zero_lt_two (zero_lt_one.trans_le hD)) hW).trans_le hw
  have hc := (power_pos h.exps hd).2.1
  obtain ⟨hq,hcount,htail⟩ :=
    power_count hr.base hm hm' hp hW hc (noise_radius hr h hs)
  have hcost := power_cost h ht₀ hm hr.base (hR.trans hq)
  refine ⟨ho,hl,ht,?_,hw,small_radius hr h hs,hR,hcost,hgain,hcount,htail⟩
  rw [mul_div_assoc]
  exact (hr.group_span hs₀).trans (mul_le_mul_of_nonneg_left (hr.length_sq h.exps hd) hs₀.le)

lemma mesh_width (h : S.Good) (hs : S.t₀ ≤ s) (ht : s ≤ T)
    (hM : 1 ≤ M) (hα : M^α ≤ T/s) (hp : 3*S.E.R^2 ≤ M^(α*S.E.a*2-x-e)) :
    3 * (M^x*S.W s) ≤ M^(-e)*S.W T := by
  have hs₀ := h.t₀_pos.trans_le hs
  have hM₀ := zero_lt_one.trans_le hM
  have hR := zero_lt_one.trans_le h.exps.R_ge
  have hB := h.pos s hs₀
  have hr := (div_le_div_iff₀ hR hB).mp (h.ratios s T hs ht).1
  have hb : (M^α)^S.E.a * S.B s ≤ S.B T*S.E.R :=
    (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow (Real.rpow_nonneg hM₀.le _) hα h.exps.a_pos.le) hB.le).trans hr
  have hu : M^(α*S.E.a*2)*S.W s ≤ S.W T*S.E.R^2 := by
    rw [← Real.rpow_mul hM₀.le] at hb
    have hu' := pow_le_pow_left₀ (by positivity) hb 2
    rw [mul_pow,mul_pow,← Real.rpow_two (M^(α*S.E.a)),← Real.rpow_mul hM₀.le] at hu'
    obtain ⟨c,hc,hw⟩ := h.square
    rw [hw,hw]
    linarith only [mul_le_mul_of_nonneg_left hu' hc.le]
  have hq : 3*S.E.R^2*M^x ≤ M^(-e)*M^(α*S.E.a*2) := by
    refine (mul_le_mul_of_nonneg_right hp (Real.rpow_nonneg hM₀.le _)).trans_eq ?_
    rw [← Real.rpow_add hM₀,← Real.rpow_add hM₀]
    congr 1
    ring
  apply le_of_mul_le_mul_right _ (pow_pos hR 2)
  linarith only [mul_le_mul_of_nonneg_right hq (power_width_pos h hs₀).le,
    mul_le_mul_of_nonneg_left hu (Real.rpow_nonneg hM₀.le (-e))]

lemma mesh_scale (hr : MeshReady S.E M d) (h : S.Good)
    (hd : d ∈ Ioo (0:ℝ) (min S.E.a (1/4))) (hs : S.t₀ ≤ s) :
    ∃ L : ℝ, s ≤ L ∧ meshCount S.E M d*L = s*M ∧
      M^d*S.W s + 2*(M^(eta S.E d)*S.W L) ≤ M^(-meshExponent S.E d)*S.W (s*M) := by
  obtain ⟨hn,hp,_,hu⟩ := hr.count h.exps hd
  have hs₀ := h.t₀_pos.trans_le hs
  have ht := le_mul_of_one_le_right hs₀.le hr.base
  have ht₀ := hs₀.trans_le ht
  have hn' : 1 ≤ (meshCount S.E M d:ℝ) := by exact_mod_cast hn
  have hn₀ := zero_lt_one.trans_le hn'
  let L := s*M/(meshCount S.E M d:ℝ)
  have hl : s ≤ L := (le_div_iff₀ hn₀).mpr (mul_le_mul_of_nonneg_left hu hs₀.le)
  have hl' : L ≤ s*M := div_le_self ht₀.le hn'
  have h₁ := mesh_width (α := 1) h hs ht hr.base
    (by rw [Real.rpow_one,mul_div_cancel_left₀ _ hs₀.ne']) hr.cut
  have h₂ := mesh_width (α := cutExponent S.E d/4) h (hs.trans hl) hl' hr.base
    (by unfold L; rw [div_div_cancel₀ ht₀.ne']; exact hp) hr.piece
  exact ⟨L,hl,mul_div_cancel₀ _ hn₀.ne',by linarith only [h₁,h₂]⟩

end TetrominoDeposition.Mix.Spread
