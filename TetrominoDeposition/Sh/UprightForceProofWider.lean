/-
Le Chen. T:sh-order, I10f. Covering any interval of fixed scaled width by narrow bins.
Book, Chapters 16 and 20.
-/
module

public import TetrominoDeposition.Sh.UprightForceTarget
public import TetrominoDeposition.Sh.UprightLocalProofRead
public import TetrominoDeposition.Shells.Variables.ScaleRatios

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Classical

namespace TetrominoDeposition.Sh.Upright.Forcing

open Graphical (Counts Time Clocks regular good)
open Shells Shells.Variables
open Cell (AxisZ)

open LocalBox (loss_iff candidates_meas candidates)

universe u

def Wide (S : Scales) (v : ℝ) : Prop :=
  ∃ h t₁ : ℝ, 0 < h ∧ S.t₀ ≤ t₁ ∧ ∀ D : ℝ, 1 ≤ D → ∃ p : ℝ, 0 < p ∧
    ∀ t : ℝ, t₁ ≤ t → ∀ (e : Time) (a b : Layer), panel e 1 t a b → ∀ z : ℝ,
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (N : Ω → Counts), Clocks P N →
        p ≤ P.real {ω | boxLoss v (h*S.B t) a b (siteWindow z (D*S.W t)) univ (N ω)}

lemma cover (z : ℝ) {D δ w : ℝ} (hδ : 0 < δ) (hw : 0 < w) {i : ℤ}
    (hi : i ∈ siteWindow z (D*w)) :
    ∃ j : Fin (⌈2*D/δ⌉₊+1), i ∈ siteWindow (z-D*w+j.val*(δ*w)) (δ*w) := by
  change |(i:ℝ)-z| ≤ D*w at hi
  let x := ((i:ℝ)-(z-D*w))/(δ*w)
  have h₀ : 0 ≤ x := div_nonneg (by linarith [abs_le.mp hi]) (by positivity)
  have h₁ : x ≤ 2*D/δ := by
    unfold x
    rw [div_le_iff₀ (by positivity : 0 < δ*w)]
    rw [← mul_assoc,div_mul_cancel₀ _ hδ.ne']
    linarith [abs_le.mp hi]
  have hj : (⌊x⌋₊:ℝ) ≤ (⌈2*D/δ⌉₊:ℝ) :=
    ((Nat.floor_le h₀).trans h₁).trans (Nat.le_ceil _)
  refine ⟨⟨⌊x⌋₊,Nat.lt_succ_of_le (by exact_mod_cast hj)⟩,?_⟩
  have h₂ := (le_div_iff₀ (by positivity : 0 < δ*w)).mp (Nat.floor_le h₀)
  have h₃ := (div_lt_iff₀ (by positivity : 0 < δ*w)).mp (Nat.lt_floor_add_one x)
  change |(i:ℝ)-(z-D*w+⌊x⌋₊*(δ*w))| ≤ δ*w
  rw [abs_le]
  constructor <;> linarith [mul_pos hδ hw]

theorem wide {S : Scales} {g : ℝ → ℝ} (hs : S.Physical g)
    (h : NarrowShortfall.{u} S (g 0)) (assoc : AssociatedClocks.{u})
    (box : BoxLaws.{u}) : Wide.{u} S (g 0) := by
  obtain ⟨c,p,δ,t₁,hc,hp,hδ,ht₁,hshort⟩ := h
  refine ⟨c/2,t₁,half_pos hc,ht₁,?_⟩
  intro D _
  let m := ⌈2*D/δ⌉₊+1
  refine ⟨(p/2)^m,by positivity,?_⟩
  intro t ht e a b hab z Ω _ P _ N hn
  let I := fun j : Fin m => siteWindow (z-D*S.W t+j.val*(δ*S.W t)) (δ*S.W t)
  let E := fun j => (candidates (g 0) (c*S.B t/2) a b (I j) univ univ)ᶜ
  have hE := assoc Ω P N hn (Fin m) false E
    (fun _ => (candidates_meas _ _ _ _ _ _ _).compl) (by
      intro j n n' hh
      exact fun h₁ => (loss_iff hh.1).mpr
        ((box.monotone _ _ a b hab.1 (I j) univ n n' hh).2 ((loss_iff hh.2.1).mp h₁)))
  have hpr (j : Fin m) : p/2 ≤ P.real {ω | N ω ∈ E j} := by
    refine ((hshort Ω P N hn).2 t ht e a b hab (z-D*S.W t+j.val*(δ*S.W t))).2.trans_eq ?_
    exact measureReal_congr ((Graphical.regular_ae hn).mono fun ω hω => (loss_iff hω).symm)
  have prod : (p/2)^m ≤ ∏ j, P.real {ω | N ω ∈ E j} := by
    simpa only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] using Finset.prod_le_prod₀ (s := Finset.univ) (fun _ _ => (half_pos hp).le)
      (fun j _ => hpr j)
  refine (prod.trans hE).trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_))
  filter_upwards [Graphical.regular_ae hn] with ω hω hmem q hq hi hconf
  obtain ⟨j,hj⟩ := cover z hδ (hs.W_pos (hs.t₀_pos.trans_le (ht₁.trans ht))) hi
  rw [div_mul_eq_mul_div]
  exact (loss_iff hω).mp (hmem j) q hq hj hconf

end TetrominoDeposition.Sh.Upright.Forcing
