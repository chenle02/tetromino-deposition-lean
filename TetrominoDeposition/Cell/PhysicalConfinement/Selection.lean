/-
Le Chen. Choose the test parameters and the common age before the marked space. Book, Chapter
16 (E:tt-strip).
-/
module

public import TetrominoDeposition.Cell.PhysicalConfinement.Cutoff
public import TetrominoDeposition.Cell.PhysicalConfinement.Deterministic

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology

namespace TetrominoDeposition.Cell.PhysicalConfinement

open Graphical PhysicalScaleRatio

open PhysicalExcess

/-- B11a. Give each of the whole-slab modulus, the whole-slab test,
the piece rewards and the piece tests at most a quarter of ε. -/
theorem confinement.{u} : PhysicalConfinement.{u} := by
  intro hmod hx α ha v B hB hf hshort hsp hno ζ L e ε T hζ hζ' hL he hε
  obtain ⟨γ,c,C,t₀,hg,hc,_,_,hZ⟩ := control_budget hmod ha hB hf hshort
  obtain ⟨A,hA,hp⟩ := small_tail (C := C) hc (show 0 < ε/4 by positivity)
  have hA₀ := zero_lt_one.trans_le hA
  obtain ⟨d,hz,hsmall⟩ := small_mesh (A := A) (L := L) (c := c) hg hζ
  let m : ℕ := 4^d
  have hcast : (m:ℝ) = 4^d := by simp [m]
  have hm : 1 ≤ m := one_le_pow₀ (by decide : 1 ≤ (4:ℕ))
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hm₀ := zero_lt_one.trans_le hm'
  rw [← hcast] at hz hsmall
  let D := 1 + (A+L)/c
  have hD : 0 < D := by unfold D; positivity
  let δ := ε/4 / (m:ℝ)
  have hδ : 0 < δ := by unfold δ; positivity
  have hδm : (m:ℝ)*δ = ε/4 := by unfold δ; field_simp
  have hδε : δ ≤ ε/4 := by rw [← hδm]; exact le_mul_of_one_le_left hδ.le hm'
  let G := (gridCount (m*D) 4:ℝ)
  obtain ⟨A',hA',hp'⟩ := small_tail (C := G*C) hc hδ
  rw [mul_assoc] at hp'
  have hA₀' := zero_lt_one.trans_le hA'
  obtain ⟨t,s,hs,ht,hw,hw',hprob⟩ := hx hmod α ha v B hB hf hshort hsp hno d
    (m*(L+A')) (m*D) (min e (ζ/8)) δ (ζ/16) (max t₀ T)
    (by positivity) (by positivity) (lt_min he (by positivity)) hδ
    (by positivity) (by linarith)
  rw [← hcast] at ht hw hw'
  have hs₁ := (le_max_left _ _).trans hs
  have hs₀ := zero_lt_one.trans_le hs₁
  obtain ⟨hsZ,hsT⟩ := max_le_iff.mp ((le_max_right _ _).trans hs)
  have hst : (s:ℝ) ≤ t := by rw [ht]; exact le_mul_of_one_le_left hs₀.le hm'
  have hu := hB.1 _ hs₀
  have hb := hB.1 _ (hs₀.trans_le hst)
  refine ⟨t,(max_le hs₁ hsT).trans hst,?_⟩
  intro Ω _ P _ N M hmks w z
  have whole := hZ hmks A z w t hA (hsZ.trans hst)
  have full := speed_budget (hprob Ω P N M hmks t (Or.inl rfl) w z).2
  have upper := budget_range (m := m) (ε := δ) fun i _ =>
    (upper_budget (D := m*D) (z := z) hu
      (fun r => hZ hmks A' r (gridTime w s i) s hA' hsZ)).mono hp' (fun _ => id)
  have pieces := budget_range (m := m) fun i _ =>
    speed_budget (hprob Ω P N M hmks s (Or.inr rfl) (gridTime w s i) z).2
  have total := (whole.both full).both (upper.both pieces)
  apply Budget.cover (p := fun ω => Confined (N ω) (M ω) w t z (v 0) (B t) ζ L e)
  refine total.mono (by linarith only [hp,hδm,hδε]) ?_
  exact fun ω h => deterministic hm hs₁ ht hb hu hg hc hL hA₀ hA₀' rfl hζ hζ'
    hz hsmall hw hw' h.1.1 h.1.2 h.2.1 h.2.2

end TetrominoDeposition.Cell.PhysicalConfinement
