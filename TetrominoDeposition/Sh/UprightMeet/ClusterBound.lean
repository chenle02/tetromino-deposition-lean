/-
Le Chen. I10i V.2. Polynomial decay for the union of missed pieces at both extremes.
Book, Chapter 20. Adapts Shells.Selected.ClusterFrequent.
-/
module

public import TetrominoDeposition.Sh.UprightMeet.ClusterUnion
public import TetrominoDeposition.Shells.Selected.ClusterScale
public import TetrominoDeposition.Shells.Selected.ClusterDecay
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Filter

namespace TetrominoDeposition.Sh.Upright.Trace.Meet

open Shells
open Variables (Scales)

universe u

lemma cluster_bound {S : Scales} {g : ℝ → ℝ} {P κ δ C : ℝ} (hp : S.Physical g)
    (hw : Winners.{u}) (hm : MissBound.{u} S (g 0)) (hk : κ ∈ Ioo (0:ℝ) (1/2))
    (hd : 0 < δ) (hC : 0 < C)
    (hcost : ∀ η : ℝ, 0 < η → ∀ᶠ T : ℝ in atTop, ∀ m : ℕ, ∀ site : Fin m → ℤ,
      (∀ i, |(site i:ℝ)| ≤ T^P) → ∀ offer : Fin m → ℝ,
        FailureAtMost.{u} (T^(-κ)) (fun X => ∀ p,
          Near X 0 T (Free site offer) (S.B (T^(1-κ))) p →
            PieceCost S (g 0) (T^(1-κ)) (T^η) p))
    (hwide : ∀ᶠ T : ℝ in atTop, ∀ m : ℕ, ∀ site : Fin m → ℤ,
      (∀ i, |(site i:ℝ)| ≤ T^P) → ∀ offer : Fin m → ℝ,
        FailureAtMost.{u} (C*T^(-δ)) (fun X =>
          ¬ Priced.Wide 0 T (S.B (T^(1-κ))) (T^(-δ)*S.W T) (.free site) offer X)) :
    ∃ θ c C : ℝ, 0 < θ ∧ 0 < c ∧ 0 < C ∧ ∀ᶠ T : ℝ in atTop,
      ∀ m : ℕ, 0 < m → ∀ site : Fin m → ℤ, (∀ i, |(site i : ℝ)| ≤ T^P) →
        ∀ offer : Fin m → ℝ, FailureAtMost.{u} (C*T^(-c))
          (MeetsOften T (T^(1-θ)) (S.B (T^(1-κ))) site offer) := by
  obtain ⟨c,d,hc,hd',hmiss⟩ := hm
  let θ := min κ δ / 5
  have hθ : 0 < θ := div_pos (lt_min hk.1 hd) (by norm_num)
  have hk' : 2*θ < κ := by
    unfold θ
    linarith only [hk.1,min_le_left κ δ]
  have hδ' : 2*θ < δ := by
    unfold θ
    linarith only [hd,min_le_right κ δ]
  obtain ⟨r₀,hm'⟩ := eventually_atTop.mp hmiss
  have ht := tendsto_rpow_atTop (by linarith only [hk.2] : 0 < 1-κ)
  have he := hcost (θ/4) (div_pos hθ (by norm_num))
  refine ⟨θ,θ/2,81+C,hθ,half_pos hθ,by linarith only [hC],?_⟩
  filter_upwards [Selected.Cluster.scheme hθ hk' hδ' hc hd',he,hwide,eventually_ge_atTop 1,
    ht.eventually (eventually_ge_atTop r₀),ht.eventually (eventually_ge_atTop S.t₀)]
    with T hplan hcontrol hdiam hT hr₀ hs₀
  intro m hm₀ site hsite offer Ω _ μ _ N hN
  obtain ⟨K,n,r,h⟩ := hplan
  have hT₀ := zero_lt_one.trans_le hT
  have hB := hp.pos _ (zero_lt_one.trans_le (hp.t₀_ge.trans hs₀))
  have hcost' := hcontrol m site hsite offer Ω μ N hN
  have hwide' := hdiam m site hsite offer Ω μ N hN
  have hmiss' := hm' r (hr₀.trans h.duration) n h.panels T
  have hex := (hw Ω μ N hN).1 T hT₀ m hm₀ site offer
  let f := Cell.stored N (fun _ => full)
  refine le_trans (cluster_union (Prod.map f f) hB.le h.panels h.pos h.fill h.fit
    (h.duration.trans h.panel_piece) (h.pay hp hT₀ hc (hs₀.trans h.duration))
    (h.wide hp hT hθ (hs₀.trans h.duration)) hex hcost' hwide'
    (z := Real.exp (-c*n)) ?_) (h.total hT hθ hk' hδ' hc hC)
  intro a ha ht' right
  exact hmiss' a hT₀ ha ht' m hm₀ site offer right Ω μ N hN

end TetrominoDeposition.Sh.Upright.Trace.Meet
