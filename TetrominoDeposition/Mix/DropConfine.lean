/-
Le Chen. Proof: step 2 of L:mix-n-41. Outside a small event every path
with a large displacement and a value that is not too low stays in the moving strip. The
motion between two ages is read on the sticky clock, so the constants do not depend on the
fraction. Book, Chapter 19.
-/
module

public import TetrominoDeposition.Mix.DropUnits
public import TetrominoDeposition.Cell.PhysicalConfinement.Deterministic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section

open MeasureTheory Set Filter

namespace TetrominoDeposition.Mix.Drop

open Graphical Cell Cell.PhysicalScaleRatio
open Ages (Diagram)
open Excess (flatSpeed physical_coe)
open Cell.PhysicalConfinement (Budget Speed Upper Confined budget_range route_mesh width_bounds
  mesh_range piece_lower grid_error grid_between grid_end grid_interval grid_age line_shift)
open Cell.PhysicalExcess (gridCount rightSite grid_mesh)

section Deterministic

variable {n : Counts} {a : Bits} {w s t : Time} {z v b u L D ζ c B B' e : ℝ} {m : ℕ}
  {x y q : ℤ} {cs : List ℤ}

/-- The value with a price for the range is at most B. -/
def RangeBound (n : Counts) (a : Bits) (w t : Time) (z v b c B : ℝ) : Prop :=
  ∀ (x y q : ℤ) (cs : List ℤ), Route n (marks a) w y (Ioc w (w+t)) cs x q →
    |(y:ℝ)-z| ≤ b^2 → ∀ (r : Time) (f : Bool) (p : ℤ), r ∈ Icc w (w+t) →
      modCutPos n (marks a) w (w+t) cs x y q r f p →
      ((q:ℝ)-(t:ℝ)*v)/b + c * (|(p:ℝ)-y| / b^2) ≤ B

/-- During the time s a path with a value above -L moves by at most ζ b². -/
def ShortMotion (n : Counts) (a : Bits) (w s t : Time) (z v b L ζ : ℝ) : Prop :=
  ∀ (x y q : ℤ) (cs : List ℤ), Route n (marks a) w y (Ioc w (w+t)) cs x q →
    |(y:ℝ)-z| ≤ b^2 → -L ≤ ((q:ℝ)-(t:ℝ)*v)/b →
      ∀ (r₁ r₂ : Time) (f₁ f₂ : Bool) (p₁ p₂ : ℤ), r₁ ∈ Icc w (w+t) → r₂ ∈ Icc w (w+t) →
        modBackAge w t r₁ ≤ modBackAge w t r₂ → modBackAge w t r₂ ≤ modBackAge w t r₁ + s →
        modCutPos n (marks a) w (w+t) cs x y q r₁ f₁ p₁ →
        modCutPos n (marks a) w (w+t) cs x y q r₂ f₂ p₂ → |(p₂:ℝ)-p₁| ≤ ζ * b^2

lemma RangeBound.upper (h : RangeBound n a w t z v b c B)
    (hq : q ∈ weightsAt n (marks a) w (w+t) x y) (hy : |(y:ℝ)-z| ≤ b^2) :
    ((q:ℝ)-(t:ℝ)*v)/b ≤ B := by
  obtain ⟨cs, hr⟩ := hq
  have hs : Route n (marks a) (w+t) y (Ioc (w+t) (w+t)) [] y 0 :=
    .stop fun _ hu => (not_lt_of_ge hu.2 hu.1).elim
  have ht := h x y q cs hr hy (w+t) false y ⟨by simp, le_rfl⟩
    ⟨[], cs, 0, q, hs, hr, rfl, (add_zero _).symm⟩
  simpa using ht

/-- From the ends of the pieces to all cuts. -/
lemma strip_of_grid (hm : 1 ≤ m) (hs : 0 < (s:ℝ)) (ht : (t:ℝ) = m * (s:ℝ))
    (hz : 1 / (m:ℝ) ≤ ζ) (h : ShortMotion n a w s t z v b L ζ)
    (hr : Route n (marks a) w y (Ioc w (w+t)) cs x q) (hy : |(y:ℝ)-z| ≤ b^2)
    (hu : -L ≤ ((q:ℝ)-(t:ℝ)*v)/b) {p : ℕ → ℤ}
    (hp : ∀ j ≤ m, modOrdCut n (marks a) w (w+t) cs x y q (gridTime w s j) (p j))
    (he : ∀ j ≤ m, |(p j:ℝ) - z - ((m:ℝ)-j)*(b^2/m)| ≤ 2*ζ*b^2) :
    inPhysicalStrip n (marks a) w t z b ζ cs x y q := by
  intro r f k hrt hpos
  have hm' : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m from hm)
  obtain ⟨i, hi, hl, hr'⟩ := grid_interval (s := s) (r := r) (w := w) hm
    (by rwa [grid_end w ht])
  have ha : modBackAge w t (gridTime w s (i+1)) ≤ modBackAge w t r :=
    sub_le_sub_left (by exact_mod_cast hr') _
  have hd : modBackAge w t r ≤ modBackAge w t (gridTime w s (i+1)) + s := by
    have hi' : (gridTime w s i:ℝ) ≤ r := by exact_mod_cast hl
    unfold modBackAge
    rw [gridTime_succ]
    push_cast
    linarith
  have h₃ := h x y q cs hr hy hu _ _ false f _ _ (grid_between w ht hi) hrt ha hd
    (hp (i+1) hi) hpos
  rw [grid_age ht] at ha hd
  have h₄ := line_shift (b := b) hm' hs ht hz ha hd
  obtain ⟨h₅, h₆⟩ := abs_le.mp (he (i+1) hi)
  obtain ⟨h₇, h₈⟩ := abs_le.mp h₃
  obtain ⟨h₉, h₁₀⟩ := abs_le.mp h₄
  apply abs_le.mpr
  constructor <;> linarith only [h₅, h₆, h₇, h₈, h₉, h₁₀]

/-- The tests for the whole interval and for its m pieces confine all paths. -/
lemma confined_of_tests (hm : 1 ≤ m) (hs : 0 < (s:ℝ)) (ht : (t:ℝ) = m * (s:ℝ))
    (hb : 0 < b) (hu : 0 < u) (hc : 0 < c)
    (hL : 0 < L) (hB : 0 < B) (hB' : 0 < B') (hd : D = 1+(B+L)/c)
    (hζ : 0 < ζ) (hζ' : ζ < 1/8) (hz : 1 / (m:ℝ) ≤ ζ)
    (hlo : 1 / (m:ℝ) ≤ u^2 / b^2) (hhi : u^2 / b^2 ≤ (1+ζ/16)/(m:ℝ))
    (h : RangeBound n a w t z v b c B) (hmot : ShortMotion n a w s t z v b L ζ)
    (htest : Speed n a w t z v b (m*(L+B')) (m*D) (min e (ζ/8)))
    (hupper : ∀ j < m, Upper n a (gridTime w s j) s z v u (m*D) B')
    (htests : ∀ j < m, Speed n a (gridTime w s j) s z v u (m*(L+B')) (m*D) (min e (ζ/8))) :
    Confined n a w t z v b ζ L e := by
  intro x y q cs hr hy hq hxy
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hD : 1 ≤ D := by rw [hd]; exact le_add_of_nonneg_right (by positivity)
  have hD' := zero_lt_one.trans_le hD
  have hy' := hy.trans (mul_le_of_le_one_left (sq_nonneg _) (show ζ ≤ 1 by linarith))
  refine ⟨?_, ?_⟩
  · obtain ⟨hw, hbu, hw'⟩ := width_bounds hm hb hu hζ hζ' hlo hhi
    obtain ⟨p, d, hp₀, hpm, hd₀, hdm, hp, hstep⟩ := route_mesh ht hr
    have hnear (j : ℕ) (hj : j < m) : |(p (j+1):ℝ)-z| ≤ ((m:ℝ)*D)*u^2 :=
      mesh_range hc hb hD' hd hw hy' hq (h x y q cs hr hy' _ false _
        (grid_between w ht hj) (hp _ hj))
    have hup (j : ℕ) (hj : j < m) :=
      hupper j hj _ _ _ (hstep j hj) (hnear j hj)
    have htotal := (le_div_iff₀ hb).mp hq
    rw [← hd₀] at htotal
    have hlow {i : ℕ} (hi : i < m) := piece_lower hL hB' hu hbu ht hdm htotal (by
      intro j hj
      simpa only [Int.cast_sub] using hup j hj) hi
    have hdist (j : ℕ) (hj : j < m) :
        (p j:ℝ) - p (j+1) ≤ (1+ζ/4)*(b^2/m) := by
      have hdj := htests j hj _ _ _ (hstep j hj) (hnear j hj)
        (by simpa only [Int.cast_sub] using hlow hj)
      refine le_trans ?_ hw'
      apply (div_le_iff₀ (by positivity : 0 < u^2)).mp
      exact hdj.trans (by linarith only [min_le_right e (ζ/8)])
    apply strip_of_grid hm hs ht hz hmot hr hy' hq hp
    exact fun _ hi => grid_error (p := p) (z := z) hm hζ (by positivity : 0 < b^2) (by rwa [hpm])
      (by rw [hp₀, hpm]; exact (le_div_iff₀ (by positivity)).mp hxy) hdist hi
  · have hw : (1:ℝ) ≤ m * D := one_le_mul_of_one_le_of_one_le hm' hD
    have hl : L ≤ (m:ℝ)*(L+B') := by nlinarith
    have hd' := htest x y q ⟨cs, hr⟩
      (hy'.trans (le_mul_of_one_le_left (sq_nonneg _) hw)) ((neg_le_neg hl).trans hq)
    exact hd'.trans (by linarith only [min_le_left e (ζ/8)])

end Deterministic

variable {S : Type*} [MeasurableSpace S] {X : Diagram S} {t s A a a₀ c F σ L W ζ : ℝ} {m : ℕ}

/-- E:mix-41 for one diagram at the age t with the scale A. -/
def MotionBound (X : Diagram S) (t A a₀ c F σ : ℝ) : Prop :=
  ∀ e z : ℝ, 0 ≤ e → ∃ G : Counts × Marks → ℝ, Measurable G ∧
    let Z := fun ω => G (slabRecord X e t ω)
    (∀ ω, 0 ≤ Z ω) ∧
    (∀ h : ℝ, 0 ≤ h → X.law.real {ω | h < Z ω} ≤ F * Real.exp (-(σ * h))) ∧
    ∀ᵐ ω ∂X.law, ∀ (cs : List ℤ) (x y q : ℤ), pathOn X e t ω cs x y q →
      |(y:ℝ) - z| ≤ A ^ 2 →
      (∀ l ∈ Icc 0 t, ∀ (b : Bool) (p : ℤ), siteOn X e t ω cs x y q l b p →
        pathValue X t A q + c * (|(p:ℝ) - y| / A ^ 2) ≤ Z ω) ∧
      ∀ l l' : ℝ, 0 ≤ l → l ≤ l' → l' ≤ t → ∀ (b b' : Bool) (p p' : ℤ),
        siteOn X e t ω cs x y q l b p → siteOn X e t ω cs x y q l' b' p' →
          pathValue X t A q +
            c * (|(p':ℝ) - p| / (A ^ 2 * ((l' - l + 1) / t) ^ a₀)) ≤ Z ω

/-- One witness bounds the range and the motion during a piece of length s ≥ 1. -/
lemma motion_budget (h : MotionBound X t A a₀ c F σ) (hs : 1 ≤ s) (hm : 1 ≤ m) (ht : t = m * s)
    (hA : 0 < A) (ha₀ : 0 < a₀) (hc : 0 < c) (hL : 0 < L) (hW : 0 < W)
    (hsmall : ((W + L)/c) * (2 / (m:ℝ)) ^ a₀ ≤ ζ) (w : Time) (z : ℝ) :
    Budget X.law (F * Real.exp (-(σ * W))) fun ω =>
      RangeBound (X.N ω) (X.B ω) w (X.physical t) z (flatSpeed X) A (c / X.d) (W / X.d) ∧
      ShortMotion (X.N ω) (X.B ω) w (X.physical s) (X.physical t) z (flatSpeed X) A
        (L / X.d) ζ := by
  have := X.prob
  have hd := X.d_pos
  have hα := X.pos
  have hm' : (0:ℝ) < m := by exact_mod_cast (show 0 < m from hm)
  have hs0 : 0 < s := by linarith
  have ht0 : 0 < t := ht ▸ mul_pos hm' hs0
  obtain ⟨G, -, -, htail, hG⟩ := h _ z (start_nonneg X w)
  refine le_trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)) (htail W hW.le)
  filter_upwards [hG] with ω hω hbad
  by_contra hno
  have hle := not_lt.1 hno
  refine hbad ⟨fun x y q cs hr hy r f p hrt hp => ?_,
    fun x y q cs hr hy hu r₁ r₂ f₁ f₂ p₁ p₂ hr₁ hr₂ h₁₂ h₂₁ hp₁ hp₂ => ?_⟩
  · have h₁ := ((hω cs x y q ((path_iff X ht0.le).2 hr) hy).1 _ (age_mem X ht0.le hrt) f p
      ((site_iff X ht0.le).2 hp)).trans hle
    rw [value_eq X ht0.le] at h₁
    rw [le_div_iff₀ hd]
    calc _ = _ := by field_simp
      _ ≤ W := h₁
  · have hl₁ := age_mem X ht0.le hr₁
    have hl₂ := age_mem X ht0.le hr₂
    have hle' : ageOf X w (X.physical t) r₁ ≤ ageOf X w (X.physical t) r₂ :=
      mul_le_mul_of_nonneg_left h₁₂ hα.le
    have hle'' : ageOf X w (X.physical t) r₂ ≤ ageOf X w (X.physical t) r₁ + s := by
      calc _ ≤ (X.α:ℝ) * (modBackAge w (X.physical t) r₁ + X.physical s) :=
            mul_le_mul_of_nonneg_left h₂₁ hα.le
        _ = _ := by rw [mul_add, alpha_physical X hs0.le]; rfl
    have h₁ := ((hω cs x y q ((path_iff X ht0.le).2 hr) hy).2 _ _ hl₁.1 hle' hl₂.2 f₁ f₂ p₁ p₂
      ((site_iff X ht0.le).2 hp₁) ((site_iff X ht0.le).2 hp₂)).trans hle
    have hu' : -L ≤ pathValue X t A q := by
      rw [value_eq X ht0.le]
      calc -L = X.d * -(L / X.d) := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left hu hd.le
    refine Cell.PhysicalConfinement.motion (m := m) hc ha₀ hA hL hW hu'
      (h := (ageOf X w (X.physical t) r₂ - ageOf X w (X.physical t) r₁ + 1) / t)
      (div_pos (by linarith) ht0) ?_ hsmall h₁
    rw [ht, div_le_div_iff₀ (by positivity) hm']
    have := mul_le_mul_of_nonneg_right
      (show ageOf X w (X.physical t) r₂ - ageOf X w (X.physical t) r₁ + 1 ≤ 2 * s by linarith)
      hm'.le
    rw [ht] at this
    linarith

/-- The values of the paths that start in a window of width D A². -/
lemma upper_budget (h : MotionBound X t A a₀ c F σ) (ht : 0 < t) (hA : 0 < A) (hW : 0 ≤ W) (D : ℝ)
    (w : Time) (z : ℝ) : Budget X.law ((gridCount D 4 : ℝ) * (F * Real.exp (-(σ * W)))) fun ω =>
      Upper (X.N ω) (X.B ω) w (X.physical t) z (flatSpeed X) A D (W / X.d) := by
  have := X.prob
  have hd := X.d_pos
  have one (u : ℝ) : Budget X.law (F * Real.exp (-(σ * W))) fun ω =>
      ∀ x y q : ℤ, q ∈ weightsAt (X.N ω) (marks (X.B ω)) w (w + X.physical t) x y →
        |(y:ℝ) - u| ≤ A ^ 2 → ((q:ℝ) - (X.physical t:ℝ) * flatSpeed X) / A ≤ W / X.d := by
    obtain ⟨G, -, -, htail, hG⟩ := h _ u (start_nonneg X w)
    refine le_trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)) (htail W hW)
    filter_upwards [hG] with ω hω hbad
    by_contra hno
    refine hbad fun x y q ⟨cs, hr⟩ hy => ?_
    have hy₀ : siteOn X (X.α * w) t ω cs x y q (ageOf X w (X.physical t) (w + X.physical t))
        false y := (site_iff X ht.le).2 ⟨[], cs, 0, q,
          .stop fun _ hu => (not_lt_of_ge hu.2 hu.1).elim, hr, rfl, (add_zero _).symm⟩
    have h₁ := ((hω cs x y q ((path_iff X ht.le).2 hr) hy).1 _
      (age_mem X ht.le ⟨le_self_add, le_rfl⟩) false y hy₀).trans (not_lt.1 hno)
    rw [value_eq X ht.le, sub_self, abs_zero, zero_div, mul_zero, add_zero] at h₁
    rwa [le_div_iff₀' hd]
  refine (budget_range (m := gridCount D 4) fun i _ => one (rightSite z D 4 A i)).mono le_rfl ?_
  intro ω ho x y q hq hy
  obtain ⟨i, hi, hle, hgap⟩ := grid_mesh (by norm_num : (0:ℝ) < 4) hA hy
  apply ho i (Finset.mem_range.mp hi) x y q hq
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hle))]
  simpa using hgap

/-- **Step 2 of L:mix-n-41** for one diagram. -/
theorem confine {W' D ξ e ε₁ ε₂ ε₃ : ℝ} (hT : MotionBound X t A a₀ c F σ)
    (hS : MotionBound X s a a₀ c F σ) (hs : 1 ≤ s) (hm : 1 ≤ m) (ht : t = m * s)
    (hA : 0 < A) (ha : 0 < a) (ha₀ : 0 < a₀) (hc : 0 < c) (hL : 0 < L) (hW : 0 < W)
    (hW' : 0 < W') (hD : D = 1 + (W + L)/c) (hζ : 0 < ζ) (hζ' : ζ < 1/8) (hz : 1 / (m:ℝ) ≤ ζ)
    (hsmall : ((W + L)/c) * (2 / (m:ℝ)) ^ a₀ ≤ ζ) (hξ : ξ = min e (ζ/8))
    (hlo : 1 / (m:ℝ) ≤ a^2 / A^2) (hhi : a^2 / A^2 ≤ (1+ζ/16)/(m:ℝ))
    (h₁ : F * Real.exp (-(σ * W)) ≤ ε₁)
    (h₂ : (gridCount (m*D) 4 : ℝ) * (F * Real.exp (-(σ * W'))) ≤ ε₂)
    (h₃ : ∀ e z : ℝ, 0 ≤ e → X.law.real (excessOn X e t A (m*(L+W')) (m*D) ξ z) ≤ ε₃)
    (h₄ : ∀ e z : ℝ, 0 ≤ e → X.law.real (excessOn X e s a (m*(L+W')) (m*D) ξ z) ≤ ε₃)
    (w : Time) (z : ℝ) :
    ∃ E : Set S, MeasurableSet E ∧ X.law.real E ≤ ε₁ + ε₃ + (m * ε₂ + m * ε₃) ∧ ∀ ω ∉ E,
      Confined (X.N ω) (X.B ω) w (X.physical t) z (flatSpeed X) A ζ (L / X.d) e := by
  have := X.prob
  have hd := X.d_pos
  have hm' : (0:ℝ) < m := by exact_mod_cast (show 0 < m from hm)
  have hs0 : 0 < s := by linarith
  have ht0 : 0 < t := ht ▸ mul_pos hm' hs0
  have hts : (X.physical t : ℝ) = m * (X.physical s : ℝ) := by
    rw [physical_coe X ht0.le, physical_coe X hs0.le, ht, mul_div_assoc]
  have hs' : 0 < (X.physical s : ℝ) := by
    rw [physical_coe X hs0.le]
    exact div_pos hs0 X.pos
  have whole := (motion_budget hT hs hm ht hA ha₀ hc hL hW hsmall w z).mono h₁ fun _ => id
  have full := speed_budget X (z := z) ht0.le hA w (h₃ _ z (start_nonneg X w))
  have upper := budget_range (P := X.law) (m := m) fun i _ =>
    (upper_budget hS hs0 ha hW'.le (m*D) (gridTime w (X.physical s) i) z).mono h₂ fun _ => id
  have pieces := budget_range (P := X.law) (m := m) fun i _ =>
    speed_budget X (z := z) hs0.le ha (gridTime w (X.physical s) i) (h₄ _ z (start_nonneg X _))
  refine (((whole.both full).both (upper.both pieces)).mono le_rfl fun ω h => ?_).cover
  have hM : ((m:ℝ) * (L + W')) / X.d = m * (L / X.d + W' / X.d) := by ring
  obtain ⟨⟨⟨g₁, g₂⟩, g₃⟩, g₄, g₅⟩ := h
  subst hξ
  simp only [hM] at g₃ g₅
  refine confined_of_tests hm hs' hts hA ha (div_pos hc hd) (div_pos hL hd) (div_pos hW hd)
    (div_pos hW' hd) ?_ hζ hζ' hz hlo hhi g₁ g₂ g₃ g₄ g₅
  rw [hD, ← add_div, div_div_div_cancel_right₀ hd.ne']

end TetrominoDeposition.Mix.Drop
