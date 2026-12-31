/-
Le Chen. The size threshold for a fixed floor fraction, uniform in the radius. Book, Chapter
16.
-/
module

public import TetrominoDeposition.Shells.Variables.Powers

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells.Variables

open Cell (AxisZ Copies RecordZ)
variable {X : AxisZ} {j N m : ℕ} {S : Scales} {V : ℝ → ℝ} {F : Shape}
  {D : Setup} {B₀ J σ L ρ ε M U A H K C Z gap n d e P t T : ℝ}

structure Sustained (D : Setup) (σ d P : ℝ) : Prop extends Tuning D σ where
  power : P ≤ d*(2*σ*(D.N:ℝ))
  cone : ∀ᶠ t : ℝ in atTop, SlowEnough D t (t^(2*σ))

/-- No upper duration cutoff is needed. The polynomial bound U=n^P
enters just once, for the initial sites of the offered paths. -/
theorem Sustained.eventual (s : Sustained D σ d P)
    (hd : 0 < d) (hm : Margin D M) {θ : ℝ} (hθ : 0 < θ) (h1 : θ ≤ 1) :
    ∀ᶠ n : ℝ in atTop, ∀ j, n^d ≤ radius j → ∀ X, Active D j X →
      Regime D j X σ M (n^P) (θ*radius j) := by
  obtain ⟨t₀,ht₀⟩ := eventually_atTop.mp
    ((eventually_ge_atTop D.L).and ((eventually_ge_atTop (1/θ)).and
      (((tendsto_rpow_atTop s.pos).eventually (eventually_ge_atTop M)).and s.cone)))
  filter_upwards [eventually_ge_atTop (1:ℝ),
    ((tendsto_rpow_atTop hd).const_mul_atTop hθ).eventually (eventually_ge_atTop t₀)]
    with n hn h
  intro j hj X hx
  have hh : t₀ ≤ θ*radius j := le_trans h (mul_le_mul_of_nonneg_left hj hθ.le)
  have hl := (ht₀ _ hh).1
  have hr := mul_le_of_le_one_left (radius_pos j).le h1
  have hL := hl.trans hr
  have big (t : ℝ) (ht : θ*radius j ≤ t) :
      reserve σ M j t ≤ t^(2*σ) ∧ SlowEnough D t (t^(2*σ)) := by
    obtain ⟨_,h₁,h₂,h₃⟩ := ht₀ t (hh.trans ht)
    exact ⟨reserve_small s.toTuning hθ j (D.unit.trans hL) ht h₁ h₂,h₃⟩
  refine ⟨hx,s.toTuning,hm,hL,hl,?_,?_⟩
  · intro t ht
    have ht' := zero_lt_one.trans_le (D.unit.trans (hl.trans ht))
    exact (big t ht).2.smaller
      (hm.pos.le.trans (reserve_lo j s.pos hm.pos.le ht')) (big t ht).1
  · intro t ht
    obtain ⟨he,hs⟩ := big t (hr.trans ht)
    exact ⟨t^(2*σ),he,power_sites s.pos s.power hn (hj.trans ht),hs⟩

end TetrominoDeposition.Shells.Variables
