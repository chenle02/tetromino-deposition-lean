/-
Le Chen. The truncated dual inside its cone, beyond it and next to it. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Costs.Duration

@[expose] public section
noncomputable section

open Set Filter

namespace TetrominoDeposition.Shells.Costs

open Variables (Scales Shape kappa)
open Shells.Dual (values phi)

variable {S : Scales} {v : ℝ → ℝ} {F : Shape} {B₀ : ℝ}

lemma value_scale {h x p : ℝ} (hh : 0 < h) :
    p*x-h*kappa v p = h*(p*(x/h)-kappa v p) := by field_simp

/-- In the cone the shape is the perspective of φ. -/
lemma shape_cone (hF : F.Valid S v B₀) {h x : ℝ} (hh : 0 < h) (hx : |x| ≤ F.q*h) :
    BddAbove (values v (x/h)) ∧ F.Φ h x = h*phi v (x/h) := by
  have hl := hF.cone h x hh hx
  have hb : BddAbove (values v (x/h)) := by
    refine ⟨F.Φ h x/h,?_⟩
    rintro _ ⟨p,rfl⟩
    have := hl.1 ⟨p,rfl⟩
    dsimp only at this ⊢
    rw [value_scale hh] at this
    rw [le_div_iff₀ hh]; linarith only [this]
  refine ⟨hb,le_antisymm (hl.2 ?_) ?_⟩
  · rintro _ ⟨p,rfl⟩
    dsimp only
    rw [value_scale hh]
    exact mul_le_mul_of_nonneg_left (Dual.value_le_phi hb p) hh.le
  · have : phi v (x/h) ≤ F.Φ h x/h := Dual.phi_le fun p => by
      have := hl.1 ⟨p,rfl⟩
      dsimp only at this
      rw [value_scale hh] at this
      rw [le_div_iff₀ hh]; linarith only [this]
    rw [le_div_iff₀ hh] at this
    linarith only [this]

/-- Every tilt up to the slope is a lower bound. -/
lemma shape_ge (hF : F.Valid S v B₀) {h x p : ℝ} (hh : 0 ≤ h) (hp : |p| ≤ F.slope) :
    p*x-h*kappa v p ≤ F.Φ h x :=
  (hF.dual h x hh).1 ⟨p,abs_le.mp hp,rfl⟩

/-- Beyond the cone the slope is the best tilt. -/
lemma shape_beyond (hS : Dual.Standing S v) (hF : F.Valid S v B₀)
    (hmax : ∀ p, p*F.q-kappa v p ≤ F.slope*F.q-kappa v F.slope)
    {h x : ℝ} (hh : 0 ≤ h) (hx : F.q*h ≤ |x|) :
    F.Φ h x ≤ F.slope*|x|-h*kappa v F.slope := by
  refine (hF.dual h x hh).2 ?_
  rintro _ ⟨p,hp,rfl⟩
  dsimp only
  have h₁ : p*x ≤ |p| * |x| := by rw [← abs_mul]; exact le_abs_self _
  have h₂ : |p| ≤ F.slope := abs_le.mpr hp
  have h₃ := mul_le_mul_of_nonneg_left (hmax |p|) hh
  rw [hS.kappa_abs] at h₃
  have h₄ := mul_le_mul_of_nonneg_right h₂ (sub_nonneg.mpr hx)
  linarith only [h₁,h₃,h₄]

lemma shape_slope (hF : F.Valid S v B₀) {h x : ℝ} (hh : 0 ≤ h) :
    F.Φ h x ≤ F.slope*|x| :=
  (hF.decreasing 0 h x le_rfl hh).trans (le_of_eq (hF.at_zero x))

/-- The value at the edge is a lower bound for all larger velocities. -/
lemma shape_edge (hF : F.Valid S v B₀) {h x : ℝ} (hh : 0 < h) (hx : F.q*h ≤ |x|)
    (hmax : ∀ p, p*F.q-kappa v p ≤ F.slope*F.q-kappa v F.slope) (hS : Dual.Standing S v) :
    h*phi v F.q ≤ F.Φ h x := by
  have h₀ : phi v F.q ≤ F.slope*F.q-kappa v F.slope := Dual.phi_le hmax
  have h₁ : F.slope*|x|-h*kappa v F.slope ≤ F.Φ h x := by
    rcases abs_choice x with e | e
    · rw [e]; exact shape_ge hF hh.le (abs_of_pos hF.slope_pos).le
    · have := shape_ge hF (x := x) (p := -F.slope) hh.le
        (by rw [abs_neg]; exact (abs_of_pos hF.slope_pos).le)
      rw [hS.kappa_neg] at this
      rw [e]; linarith only [this]
  have h₂ := mul_le_mul_of_nonneg_left h₀ hh.le
  have h₃ := mul_le_mul_of_nonneg_left hx hF.slope_pos.le
  linarith only [h₁,h₂,h₃]

/-- A little outside the cone φ is still at most (1+ε)Φ. The width of the
margin is chosen before the scale r of the edge. -/
lemma shape_margin (hS : Dual.Standing S v) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ r₀ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ S.t₀ ≤ r₀ ∧ ∀ (F : Shape) (B₀ r : ℝ), r₀ ≤ r →
      F.Valid S v B₀ → F.q = S.u r →
      (∀ p, p*F.q-kappa v p ≤ F.slope*F.q-kappa v F.slope) →
      ∀ h x : ℝ, 0 < h → |x| ≤ (1+δ)*F.q*h → h*phi v (x/h) ≤ (1+ε)*F.Φ h x := by
  obtain ⟨c,C,hc,-,he⟩ := (Dual.dualLemmas S v hS).1
  obtain ⟨r₁,hr₁⟩ := eventually_atTop.mp he
  obtain ⟨G,r₂,hG,hr₂,hd⟩ := duration_cost hS (Q := 2) (ξ := c*ε/2) (by norm_num)
    (by positivity)
  let δ := min 1 (ε/2/(1+G/c))
  have hδ : 0 < δ := by positivity
  have hδ₁ : δ ≤ 1 := min_le_left _ _
  have hδ₂ : δ*(1+G/c) ≤ ε/2 := by
    rw [← le_div_iff₀ (by positivity)]; exact min_le_right _ _
  refine ⟨δ,max r₁ r₂,hδ,hδ₁,hr₂.trans (le_max_right _ _),?_⟩
  intro F B₀ r hr hF hq hmax h x hh hx
  rcases le_or_gt |x| (F.q*h) with hin | hout
  · obtain ⟨-,e⟩ := shape_cone hF hh hin
    rw [← e]
    have := hF.nonneg h x hh.le
    have := mul_nonneg hε.le this
    linarith only [this]
  have hr₀ : 0 < r := hS.t₀_pos.trans_le (hr₂.trans ((le_max_right _ _).trans hr))
  have hB := hS.B_pos hr₀
  have hq₀ := hF.q_pos
  obtain ⟨-,hlow,-⟩ := hr₁ r ((le_max_left _ _).trans hr)
  rw [← hq] at hlow
  let t := |x|/F.q
  have ht : h ≤ t := (le_div_iff₀ hq₀).mpr (by linarith only [hout])
  have ht₂ : t ≤ (1+δ)*h := (div_le_iff₀ hq₀).mpr (by linarith only [hx])
  have ht₀ : 0 < t := hh.trans_le ht
  have hxt : |x/t| = F.q := by
    rw [abs_div,abs_of_pos ht₀]; simp only [t]
    have : 0 < |x| := (mul_pos hq₀ hh).trans hout
    field_simp
  have hxh : |x/h| ≤ 2*S.u r := by
    rw [abs_div,abs_of_pos hh,div_le_iff₀ hh,← hq]
    refine hx.trans ?_
    have := mul_le_mul_of_nonneg_right hδ₁ (mul_nonneg hq₀.le hh.le)
    linarith only [this]
  have hb := hd r h t x ((le_max_right _ _).trans hr) hh ht₀ hxh
    (by rw [hxt,hq]; have := hF.q_pos; rw [hq] at this; linarith only [this])
  have hpe : phi v (x/t) = phi v F.q := by
    rcases abs_choice (x/t) with e | e
    · rw [← hxt,e]
    · have : x/t = -F.q := by rw [← hxt,e,neg_neg]
      rw [this]
      unfold phi values
      congr 1
      ext a
      constructor
      · rintro ⟨p,rfl⟩
        exact ⟨-p,by simp only [hS.kappa_neg]; ring⟩
      · rintro ⟨p,rfl⟩
        exact ⟨-p,by simp only [hS.kappa_neg]; ring⟩
  rw [hpe,abs_of_nonneg (sub_nonneg.mpr ht)] at hb
  have hedge := shape_edge hF hh hout.le hmax hS
  -- the errors in units of h φ(q)
  have hu : h*(S.B r/r) ≤ h*phi v F.q/c := by
    rw [le_div_iff₀ hc]
    have := mul_le_mul_of_nonneg_left hlow hh.le
    calc _ = h*(c*S.B r/r) := by ring
      _ ≤ _ := this
  have h₀ : 0 ≤ h*phi v F.q := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hlow hh.le)
    positivity
  have h₁ : (c*ε/2*h+G*(t-h))/r*S.B r ≤ (c*ε/2+G*δ)*(h*phi v F.q/c) := by
    have : c*ε/2*h+G*(t-h) ≤ (c*ε/2+G*δ)*h := by
      have := mul_le_mul_of_nonneg_left ht₂ hG.le
      linarith only [this]
    calc _ ≤ (c*ε/2+G*δ)*h/r*S.B r := by gcongr
      _ = (c*ε/2+G*δ)*(h*(S.B r/r)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hu (by positivity)
  have h₂ : t*phi v F.q ≤ (1+δ)*(h*phi v F.q) := by
    have hp : 0 ≤ phi v F.q := le_trans (by positivity) hlow
    calc _ ≤ (1+δ)*h*phi v F.q := mul_le_mul_of_nonneg_right ht₂ hp
      _ = _ := by ring
  have h₃ : (c*ε/2+G*δ)*(h*phi v F.q/c) = (ε/2+G/c*δ)*(h*phi v F.q) := by field_simp
  have h₄ := mul_le_mul_of_nonneg_right hδ₂ h₀
  have h₅ : h*phi v (x/h) ≤ (1+ε)*(h*phi v F.q) := by
    rw [h₃] at h₁
    linarith only [hb,h₁,h₂,h₄]
  exact h₅.trans (mul_le_mul_of_nonneg_left hedge (by positivity))

end TetrominoDeposition.Shells.Costs
