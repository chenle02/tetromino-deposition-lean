/-
Le Chen. Scales on one of n equal pieces of a fixed horizon interval. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.HorizonRatio

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Ages.Diagram

variable {Ω : Type*} [MeasurableSpace Ω] {X : Diagram Ω}
  {u θ cap T K r a c C γ M : ℝ}

lemma fraction_scales (hs : X.ScoreBounds a c C) (hv : X.SpeedInput a γ M)
    (hu : |u| ≤ a) (hc : 0 < cap) (hθ : θ ∈ Ioo (0:ℝ) (1/4))
    (hK : 1 ≤ K) (hr : r ∈ Icc 1 T) {n : ℕ} (hn : 1 ≤ n) (hn' : (n:ℝ) ≤ r) :
    let p := r/n
    let D := X.budget u θ T K
    let w := X.localWidth u θ cap T K
    let l := X.localSlope u θ cap T K
    p ∈ Icc 1 T ∧ p ≤ r ∧ D p = D r/(n:ℝ)^θ ∧ w r ≤ n*w p ∧ l r ≤ l p ∧
      D r ≤ n*(l r*w p) ∧ p ≤ r/(n:ℝ)^θ := by
  let p := r/n
  have hn₀ : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have hr₀ := zero_lt_one.trans_le hr.1
  have hp : 1 ≤ p := (one_le_div hn₀).mpr hn'
  have hp₀ := zero_lt_one.trans_le hp
  have hpr : p ≤ r := div_le_self hr₀.le (by exact_mod_cast hn)
  have hpT : p ∈ Icc 1 T := ⟨hp,hpr.trans hr.2⟩
  have he : r/p = n := div_div_cancel₀ hr₀.ne'
  have hD := budget_pos (θ := θ) hs hu hK hr
  have hE := budget_pos (θ := θ) hs hu hK hpT
  have hb := budget_ratio (θ := θ) hs hu hK hp hpr hr.2
  have hb' := (budget_ratio_bounds hs hu hK hp hpr hr.2 hθ.1 hθ.2).2
  have hd : X.budget u θ T K r / r ≤ X.budget u θ T K p / p := by
    rw [div_le_div_iff₀ hr₀ hp₀,mul_comm _ r]
    exact (div_le_div_iff₀ hE hp₀).mp hb'
  have hw := (localWidth_ratio hs hv hu hc hθ hK hr ⟨hp,hpr⟩).2
  rw [he] at hb hw
  rw [hb,he] at hb'
  have hw' := (div_le_iff₀ (local_scales (θ := θ) hs hv hu hc hK hpT).2.2.2.2.1).mp hw
  refine ⟨hpT,hpr,?_,hw',(cutoff_order hv hc u hr₀ hp₀ hD hE hd).1,?_,?_⟩
  · rw [← hb,div_div_cancel₀ hD.ne']
  · rw [mul_left_comm]
    exact (div_le_iff₀' (local_scales (θ := θ) hs hv hu hc hK hr).2.1).mp hw'
  exact div_le_div_of_nonneg_left hr₀.le (Real.rpow_pos_of_pos hn₀ θ) hb'

end TetrominoDeposition.Ages.Diagram
