/- Le Chen. IV.3(1). Apply both alternatives of the square cut estimate. Adapted from
Free/Rates. The finite floor uses Cut/AtCut. Book, Chapters 16 and 20. -/
module

public import TetrominoDeposition.Sh.CutMass.Meetings.Diameter.Rate.Events
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Filter

namespace TetrominoDeposition.Sh.Ramp.Rate

open Graphical Shells Anchor Cuts.Parts.Supply Cuts.Parts.Supply.Meetings
open Shells.Variables (Scales)
open Shells.Diameter

universe u

variable {S : Scales} {g : ℝ → ℝ} {κ D d : ℝ}

/-- A single choice of panel parameters suffices for all prices and both
events. Use the mesh exponent for the interval bound too. -/
lemma single_law (tails : AnchorInverseScale.{u}) (gain : ConfinedGain.{u})
    (costs : AnchorSlabCosts.{u}) (motion : FreeMotion.{u})
    (hg : Cuts.Speed.{u} g) (hs : S.Physical g)
    (hD : 1 ≤ D) (hκ : κ ∈ Ioo (0 : ℝ) (1/2)) (hd : d ∈ Ioo (0:ℝ) (min S.a (1/4)))
    {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N : Ω → Counts} (hn : Clocks P N) :
    ∃ C T₀ : ℝ, 0 < C ∧ 1 ≤ T₀ ∧
      ∀ T : Time, T₀ ≤ T → ∀ A : Sources, (∀ i, |(A.site i : ℝ)| ≤ (T:ℝ)^D) →
        let b := S.B ((T:ℝ)^(1-κ))
        let r := (T:ℝ)^(-(κ*meshExponent S d))
        (∀ y, P.real {ω | Vacancy.maximum (N ω) T A ∈ Icc y (y+b)} ≤ C*r) ∧
        P.real {ω | N ω ∈ separated T A b (r*S.W T)} ≤ C*r := by
  let J := D/κ+1
  have hJ : 1 ≤ J := le_add_of_nonneg_left (div_nonneg (zero_le_one.trans hD) hκ.1.le)
  let F := Cut.fromFilm tails gain hg hs hn
  obtain ⟨U⟩ := F.has_choice
  have hu := U.p_pos
  let C := 1+24/U.p
  have hC : 1 ≤ C := le_add_of_nonneg_right (by positivity)
  have hc := U.large hd hJ 1
  have ha := Free.mesh hs (P.prod P) (Free.sample N) hd hC
  have hε := mul_pos hκ.1 (power_pos hs hd).2.2.2.1
  have hα := add_pos (mul_pos hκ.1 (zero_lt_one.trans_le (loss_ge hJ))) zero_lt_one
  obtain ⟨K,t₀,hord⟩ := Free.ordinary costs motion g S hg hs D κ _ _ hD hκ hε hα hn
  have hκ' : 0 < 1-κ := by linarith only [hκ.2]
  have hm := tendsto_rpow_atTop hκ.1
  obtain ⟨T₀,hT₀⟩ := eventually_atTop.1
    (((((eventually_ge_atTop S.t₀).and (eventually_ge_atTop t₀)).and (eventually_ge_atTop K)).and
      (hm.eventually (hc.and ha))).and
      (((tendsto_rpow_atTop hκ').eventually (eventually_ge_atTop U.t₀)).and
        (hm.eventually (eventually_ge_atTop (1/S.W S.t₀)))))
  refine ⟨1+4*C,max 1 T₀,by linarith only [hC],le_max_left _ _,?_⟩
  intro T hT A hA
  obtain ⟨⟨⟨⟨hT',ho⟩,hk⟩,hcut,hmesh⟩,hs',hw⟩ := hT₀ T ((le_max_right _ _).trans hT)
  let M := (T:ℝ)^κ
  let s := (T:ℝ)^(1-κ)
  have ht := hs.t₀_ge.trans hT'
  have hp := zero_lt_one.trans_le ht
  have he : s*M = (T:ℝ) := by
    unfold s M
    rw [← Real.rpow_add hp,sub_add_cancel,Real.rpow_one]
  have hf : (Free.layout A).fits (M^J*S.W (s*M)) (1*S.W (s*M)) := by
    rw [he]
    exact specialize_fit (P:=D) hs hκ.1 hT' hw hA
  obtain ⟨E,hE,hgood⟩ := hord T ho A hA
  have hprob : (P.prod P).real {ω | Uncontrolled S (g 0) (-(T:ℝ)) s M d
      (Free.layout A) A.offer (Free.sample N ω)} ≤ M^(-loss J) := by
    refine (Free.two_of_one (E:=E) hn he ?_).trans (hE.trans (Free.absorb_loss hp hk))
    unfold M
    rw [← Real.rpow_mul hp.le]
    exact hgood
  have hm₁ : 1 ≤ M := Real.one_le_rpow ht hκ.1.le
  have hpow : M^(-meshExponent S d) = (T:ℝ)^(-(κ*meshExponent S d)) := by
    rw [← mul_neg,Real.rpow_mul hp.le]
  constructor
  · intro y
    have hi : before (-(T:ℝ)) ∈ Icc (before (-(T:ℝ))) (after (-(T:ℝ)+s*M)) := by
      rw [he,neg_add_cancel]
      exact ⟨le_rfl,by simpa only [pre,post,NNReal.coe_zero,neg_zero] using
        (pre_le_post T).trans (post_zero T)⟩
    refine (interval hn he A y).trans ((Cut.at_cut F hd hJ (hcut s hs') hi
      (.inl rfl) hf A.offer (some y) hprob).trans ?_)
    rw [← hpow]
    exact mul_le_mul (show C ≤ 1+4*C by linarith only [hC])
      (Real.rpow_le_rpow_of_exponent_le hm₁ (neg_le_neg (mesh_pos hs hd).2))
      (Real.rpow_nonneg (zero_le_one.trans hm₁) _) (by linarith only [hC])
  · have hb := hprob.trans (Real.rpow_le_rpow_of_exponent_le hm₁ (neg_le_neg (loss_ge hJ)))
    have hwide := hmesh s (U.t_ge.trans hs') (-(T:ℝ)) A.size (Free.layout A) A.offer hb
      (fun c hi hl => Cut.at_cut F hd hJ (hcut s hs') hi hl hf A.offer none hprob)
    have hx := (Free.one_of_two (A:=A) (S:=S) hn he).trans hwide
    rw [he,hpow] at hx
    exact (separated_le hn).trans hx

end TetrominoDeposition.Sh.Ramp.Rate
