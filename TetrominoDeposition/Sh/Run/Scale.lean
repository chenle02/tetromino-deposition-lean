/-
Le Chen. P:sh-chord A2, Chapter 20. Convert the last-step tests of Cell.ExitStep to a jar of
arbitrary speed and depth. The allowance for the displacement is measured in physical units.
-/
module

public import TetrominoDeposition.Cell.VelocityRunClosure

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Sh.Link.Run

open Graphical Cell Cell.Chord

variable {v : ℝ → ℝ} {K D V g b l X h θ r : ℝ}

/-- Add the given depth to the speed, then change the time unit. -/
def adjusted (v : ℝ → ℝ) (D K x : ℝ) : ℝ := (v x + D) / K

theorem adjusted_convex (hv : ConvexOn ℝ univ v) (D : ℝ) (hK : 0 < K) :
    ConvexOn ℝ univ (adjusted v D K) := by
  refine ⟨convex_univ, ?_⟩
  intro x hx y hy a c ha hc hac
  have he := hv.2 hx hy ha hc hac
  simp only [smul_eq_mul, adjusted] at he ⊢
  rw [← mul_div_assoc, ← mul_div_assoc, ← add_div]
  apply div_le_div_of_nonneg_right _ hK.le
  linarith [congrArg (fun w : ℝ => w*D) hac]

theorem adjusted_objective (v : ℝ → ℝ) (D : ℝ) (hK : 0 < K) (l X x : ℝ) :
    objective (adjusted v D K) (K*l) X x = objective v l X x + l*D := by
  unfold objective adjusted
  field_simp
  ring

theorem adjusted_best (hv : ConvexOn ℝ univ v) (D : ℝ) (hK : 0 < K)
    (hV : 0 < V) (l X : ℝ) :
    bestValue (adjusted v D K) V (K*l) X = bestValue v V l X + l*D := by
  have hw := adjusted_convex hv D hK
  obtain ⟨x,hx,ex,_⟩ := best_point hw hV (K*l) X
  obtain ⟨y,hy,ey,_⟩ := best_point hv hV l X
  apply le_antisymm
  · rw [ey, ← adjusted_objective v D hK]
    exact best_le hw hV _ _ hy
  · rw [ex, adjusted_objective v D hK]
    exact add_le_add_left (best_le hv hV _ _ hx) _

/-- At duration K l the old reward p is replaced by p + θ l D.
The two deterministic depth terms then cancel when joining the pieces. -/
theorem safe (hv : ConvexOn ℝ univ v) (hK : 1 ≤ K)
    (hf : ∀ x y, |v x - v y| ≤ K*|x-y|) (hV : 1 < V) (hg : 0 < g)
    (hc : v 0 + D ≤ g*(V-1)) (hs : ∀ x, (b+g)*|x|-D ≤ v x)
    (hb : b ≤ K) (hb' : 4*θ*K ≤ b) (hl : 0 < l) (hX : |X| ≤ b*l)
    (hh : 0 < h) (hh' : 2*h ≤ l) (hθ : 0 < θ) (hu : θ ≤ 1/13)
    (hr : 0 < r) (hr' : r ≤ 1) (hd : 12*K*θ*l*r ≤ h) :
    ∃ y ∈ Icc (-V) V, ∃ U : Finset ℝ,
      U.card ≤ 3 ∧ (∀ u ∈ U, |u| ≤ V+1) ∧
      ∀ p Z : ℝ, θ*l*v y-θ*h ≤ p+y*Z →
        (∀ u ∈ U, p+u*Z ≤ θ*l*v u+θ*h) →
        let t := (1-θ)*l
        bestValue v V l X - h ≤ bestValue v V t (X-Z) + p ∧
        |X-Z| ≤ b*t + 12*θ*h/r := by
  have hk : 0 < K := zero_lt_one.trans_le hK
  have lip : ∀ x y, |adjusted v D K x - adjusted v D K y| ≤ |x-y| := by
    intro x y
    rw [adjusted, adjusted, ← sub_div, add_sub_add_right_eq_sub, abs_div, abs_of_pos hk,
      div_le_iff₀ hk, mul_comm]
    exact hf x y
  have hhK : 2*h ≤ K*l := hh'.trans (le_mul_of_one_le_left hl.le hK)
  have mul (a w : ℝ) : a/K * (K*w) = a*w := by rw [← mul_assoc, div_mul_cancel₀ _ hk.ne']
  have test (w : ℝ) : θ*(K*l)*adjusted v D K w = θ*l*v w + θ*l*D := by
    unfold adjusted
    field_simp
  obtain ⟨y,hy,U,hU,hU',H⟩ := safeVelocityStep (adjusted v D K) (adjusted_convex hv D hk)
    lip V (g/K) (b/K) (K*l) X h θ r hV (div_pos hg hk)
    (by rw [adjusted, div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right hc hk.le)
    (fun x => by
      rw [adjusted, ← add_div, div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right (by linarith [hs x]) hk.le)
    ((div_le_one hk).mpr hb) ((le_div_iff₀ hk).mpr hb') (mul_pos hk hl)
    (by rwa [mul]) hh hhK hθ hu hr hr' (by convert hd using 1; ring)
  refine ⟨y,hy,U,hU,hU',?_⟩
  intro p Z hp hU''
  obtain ⟨hc',hd'⟩ := H (p+θ*l*D) Z (by rw [test]; linarith only [hp])
    (fun u hu' => by rw [test]; linarith only [hU'' u hu'])
  have hV' : 0 < V := by linarith
  rw [show (1-θ)*(K*l) = K*((1-θ)*l) by ring,
    adjusted_best hv D hk hV', adjusted_best hv D hk hV'] at hc'
  rw [show (1-θ)*(K*l) = K*((1-θ)*l) by ring, mul] at hd'
  exact ⟨by linarith only [hc'], hd'⟩

end TetrominoDeposition.Sh.Link.Run
