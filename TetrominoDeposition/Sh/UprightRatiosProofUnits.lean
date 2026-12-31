/-
Le Chen. T:sh-order, I10b. P:sh-bar-count II. Book, Chapter 20. Use integer route rewards
at the inverse scale for the physical speed.
-/
module

public import TetrominoDeposition.Sh.UprightRatiosProofVariance

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Sh.Upright.Ratios

open Graphical
open Shells Shells.Variables
open Cell (Bits)

open Cell (PhysicalScaleProps StrictDrop)
universe u
variable {g B : ℝ → ℝ}

def velocity (g : ℝ → ℝ) (h : ℝ) : ℝ := 4 * g (h/4)

/-- Since the inverse equation contains both height and slope units,
the rescaling of time in the argument of B is quadratic. -/
def width (B : ℝ → ℝ) (s : ℝ) : ℝ := B (16*s) / 4

lemma velocity_zero (g : ℝ → ℝ) : velocity g 0 = 4 * g 0 := by simp [velocity]

lemma velocity_eq (hs : Speed.{u} g) {Ω : Type u} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {N : Ω → Counts} (hn : Clocks P N) :
    Cell.velocity P N (fun _ => M) = velocity g := by
  ext h
  have hv := (hs.2.2.2 Ω P N hn).1 (h/4)
  rw [mul_div_cancel₀ _ (show (4:ℝ) ≠ 0 by norm_num)] at hv
  unfold velocity
  rw [← hv]
  change _ = 4 * (Cell.velocity P N (fun _ => M) h / 4)
  ring

lemma convex (hs : Speed.{u} g) : ConvexOn ℝ univ (velocity g) := by
  refine ⟨convex_univ,?_⟩
  intro x _ y _ a b ha hb hab
  have h := hs.2.1.2 (mem_univ (x/4)) (mem_univ (y/4)) ha hb hab
  simp only [velocity,smul_eq_mul] at *
  rw [show (a*x+b*y)/4 = a*(x/4)+b*(y/4) by ring]
  linarith only [h]

lemma units (hB : PhysicalScaleProps g B) :
    PhysicalScaleProps (velocity g) (width B) := by
  obtain ⟨hp,hc,hm,ht,hi,hs⟩ := hB
  have hpos {s : ℝ} (hs : 0 < s) : 0 < 16*s := by positivity
  have hcts : ContinuousOn (fun s : ℝ => 16*s) (Ioi 0) := by fun_prop
  refine ⟨fun s h => div_pos (hp _ (hpos h)) (by norm_num),
    (hc.comp hcts fun _ h => hpos h).div_const 4,?_,?_,?_,?_⟩
  · intro s hs t ht h
    exact div_le_div_of_nonneg_right (hm (hpos hs) (hpos ht) (by gcongr)) (by norm_num)
  · exact (ht.comp (tendsto_id.const_mul_atTop (by norm_num : (0:ℝ)<16))).atTop_div_const
      (by norm_num : (0:ℝ)<4)
  · intro t h
    have h₁ := hi (16*t) (hpos h)
    simp only [kappa,velocity,width,zero_div]
    rw [show 1 / (B (16*t)/4) / 4 = 1/B (16*t) by ring]
    unfold kappa at h₁
    linarith only [h₁]
  · intro s t h hst
    have h₁ := hs (16*s) (16*t) (hpos h) (by gcongr)
    rw [mul_div_mul_left _ _ (by norm_num : (16:ℝ) ≠ 0)] at h₁
    rw [width,width,div_div_div_cancel_right₀ (by norm_num : (4:ℝ) ≠ 0)]
    exact h₁

lemma width_bounds (hB : PhysicalScaleProps g B) {s : ℝ} (hs : 0 < s) :
    B s/4 ≤ width B s ∧ width B s ≤ B s := by
  have h : s ≤ 16*s := by linarith
  refine ⟨div_le_div_of_nonneg_right (hB.2.2.1 hs (hs.trans_le h) h) (by norm_num),?_⟩
  have h₁ := hB.2.2.2.2.2 s (16*s) hs h
  rw [mul_div_cancel_right₀ _ hs.ne', show Real.sqrt 16 = 4 by rw [show (16:ℝ) = 4^2 by norm_num,Real.sqrt_sq (by norm_num)],
    div_le_iff₀ (hB.1 s hs)] at h₁
  unfold width
  linarith only [h₁]

lemma width_lower (hs : Preliminary.{u} B) :
    ∃ a c t₀ : ℝ, 0 < a ∧ 0 < c ∧ 1 ≤ t₀ ∧
      ∀ s t, t₀ ≤ s → s ≤ t → c * (t/s)^a ≤ width B t / width B s := by
  obtain ⟨a,c,_,t₀,ha,hc,_,ht,h,-⟩ := hs
  refine ⟨a,c,t₀,ha,hc,ht,?_⟩
  intro s t hs ht'
  have h₁ := h (16*s) (16*t) (by linarith) (by gcongr)
  rw [mul_div_mul_left _ _ (by norm_num : (16:ℝ) ≠ 0)] at h₁
  rw [width,width,div_div_div_cancel_right₀ (by norm_num : (4:ℝ) ≠ 0)]
  exact h₁

lemma unscale_drop (hd : StrictDrop (width B)) : StrictDrop B := by
  obtain ⟨J,hJ,θ,hθ,hθ',t₀,hd⟩ := hd
  refine ⟨J,hJ,θ,hθ,hθ',16*t₀,?_⟩
  intro s hs
  have h := hd (s/16) (by linarith)
  simp only [width,show 16*(J*(s/16)) = J*s by ring,show 16*(s/16) = s by ring] at h
  convert h using 1 <;> ring

end TetrominoDeposition.Sh.Upright.Ratios
