/- Le Chen. IV.3. Choose the two powers and absorb the ordinary exception. Book, Chapters 16
and 20. -/
module

public import TetrominoDeposition.Sh.CutMass.Meetings.Diameter.Free.Mesh
public import TetrominoDeposition.Sh.CutMass.Meetings.Diameter.Free.Events
public import TetrominoDeposition.Shells.Diameter.SpecializeFit
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Filter
open scoped NNReal ENNReal

namespace TetrominoDeposition.Sh.Cuts.Parts.Supply.Meetings.Free

open Graphical Shells Anchor
open Shells.Variables (Scales)
open Shells.Diameter

universe u

variable {S : Scales} {g : ℝ → ℝ} {D κ J d : ℝ}

lemma absorb_loss {T K : ℝ} (hT : 0 < T) (hk : K ≤ T) :
    K*T^(-(κ*loss J + 1)) ≤ (T^κ)^(-loss J) := by
  refine (mul_le_mul_of_nonneg_right hk (Real.rpow_nonneg hT.le _)).trans_eq ?_
  rw [← Real.rpow_mul hT.le,show κ * -loss J = 1 + -(κ*loss J + 1) by ring,
    Real.rpow_add hT,Real.rpow_one]

/-- Use the deterministic estimate only at the ratio T^κ. The explicit
failure premise is paid before summing probabilities over the mesh. -/
lemma single_law (cut : Ramp.FixedCut.{u}) (hg : Speed.{u} g) (hs : S.Physical g)
    (hD : 1 ≤ D) (hκ : κ ∈ Ioo (0 : ℝ) (1/2)) (hd : d ∈ Ioo (0:ℝ) (min S.a (1/4)))
    {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N : Ω → Counts} (hn : Clocks P N)
    (ho : ∃ K t₀ : ℝ, ∀ T : Time, t₀ ≤ (T:ℝ) → ∀ A : Sources,
      (∀ i, |(A.site i : ℝ)| ≤ (T:ℝ)^D) →
      ∃ E : Set Ω, P.real Eᶜ ≤ K * (T:ℝ)^(-(κ*loss (D/κ+1)+1)) ∧
        ∀ ω ∈ E, ∀ p, Near T A (S.B ((T:ℝ)^(1-κ))) (N ω) p →
          Ramp.RangeCost S (g 0) ((T:ℝ)^(1-κ)) ((T:ℝ)^(κ*Diameter.eta S d)) p) :
    ∃ δ C T₀ : ℝ, 0 < δ ∧ 0 < C ∧ 1 ≤ T₀ ∧
      ∀ T : Time, T₀ ≤ T → ∀ A : Sources, (∀ i, |(A.site i : ℝ)| ≤ (T:ℝ)^D) →
        P.real {ω | N ω ∈ bad T A (S.B ((T:ℝ)^(1-κ)))
          ((T:ℝ)^(-δ)*S.W T)} ≤ C*(T:ℝ)^(-δ) := by
  let J := D/κ+1
  have hJ : 1 ≤ J := le_add_of_nonneg_left (div_nonneg (zero_le_one.trans hD) hκ.1.le)
  obtain ⟨C,t,hC,ht,hc⟩ := cut g S hg hs d J 1 hd hJ le_rfl Ω P N hn
  obtain ⟨K,t₀,hord⟩ := ho
  have hκ' : 0 < 1-κ := by linarith only [hκ.2]
  have hm := tendsto_rpow_atTop hκ.1
  have ha := mesh hs (P.prod P) (sample N) hd (show 1 ≤ 1+C by linarith)
  obtain ⟨T₀,hT₀⟩ := eventually_atTop.1
    (((((eventually_ge_atTop S.t₀).and (eventually_ge_atTop t₀)).and (eventually_ge_atTop K)).and
      (hm.eventually (hc.and ha))).and
      (((tendsto_rpow_atTop hκ').eventually (eventually_ge_atTop t)).and
        (hm.eventually (eventually_ge_atTop (1/S.W S.t₀)))))
  refine ⟨κ*meshExponent S d,1+4*(1+C),max 1 T₀,mul_pos hκ.1 (mesh_pos hs hd).1,
    by positivity,le_max_left _ _,?_⟩
  intro T hT A hA
  obtain ⟨⟨⟨⟨hT',ho'⟩,hk⟩,hcut,hmesh⟩,hs',hw⟩ := hT₀ T ((le_max_right _ _).trans hT)
  let M := (T:ℝ)^κ
  let s := (T:ℝ)^(1-κ)
  have hT₁ := hs.t₀_ge.trans hT'
  have hp := zero_lt_one.trans_le hT₁
  have he : s*M = (T:ℝ) := by
    unfold s M
    rw [← Real.rpow_add hp,sub_add_cancel,Real.rpow_one]
  have hf : (layout A).fits (M^J*S.W (s*M)) (1*S.W (s*M)) := by
    rw [he]
    exact specialize_fit (P:=D) hs hκ.1 hT' hw hA
  obtain ⟨E,hE,hgood⟩ := hord T ho' A hA
  have hprob : (P.prod P).real {ω | Ramp.Uncontrolled S (g 0) (-(T:ℝ)) s M d
      (layout A) A.offer (sample N ω)} ≤ M^(-loss J) := by
    refine (two_of_one (E:=E) hn he ?_).trans (hE.trans (absorb_loss hp hk))
    unfold M
    rw [← Real.rpow_mul hp.le]
    exact hgood
  have hb := hprob.trans (Real.rpow_le_rpow_of_exponent_le
    (Real.one_le_rpow hT₁ hκ.1.le) (neg_le_neg (loss_ge hJ)))
  have hwide := hmesh s (ht.trans hs') (-(T:ℝ)) A.size (layout A) A.offer hb (by
    intro c hi hc'
    exact (hcut s hs' _ c hi hc' _ _ hf _ hprob).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one)
        (Real.rpow_nonneg (Real.rpow_nonneg hp.le _) _)))
  have hx := (one_of_two (A:=A) (S:=S) hn he).trans hwide
  rw [he,← Real.rpow_mul hp.le κ (-meshExponent S d),mul_neg] at hx
  exact hx

end TetrominoDeposition.Sh.Cuts.Parts.Supply.Meetings.Free
