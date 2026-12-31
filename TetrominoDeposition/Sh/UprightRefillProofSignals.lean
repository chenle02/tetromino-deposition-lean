/-
Le Chen. T:sh-order, I13 R4. L:sh-i13. Two nested events on the finite mesh. Adapted from
Exchange.OptionsModelCount. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.UprightRefillProofCountSupply
public import TetrominoDeposition.Sh.UprightRefillProofSchedule

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory Set Filter Function ProbabilityTheory
open scoped NNReal ENNReal Classical Topology

namespace TetrominoDeposition.Sh.Upright.Refill

open Graphical (Counts good regular ring Clocks Time)
open Shells Anchor Exchange Cuts CuttingPlanarity
open Shells.Variables (Scales radius)
universe u v

open Cell (AxisZ)
open Exchange.ModelCount

def crate (S : Scales) (d : Data) (D : ℝ) (j : ℕ) (a : Index) : Box :=
  ⟨d,location S (radius j) a,radius j,S.W (radius j),S.B (radius j),D⟩

abbrev Events := ℕ → Index → Set AxisZ

structure Signals (μ : Measure AxisZ) (S : Scales) (s : Schedule) (d : Data) (ρ σ : ℝ)
    (G : ℝ → Count.Centre → Set AxisZ) (I T : Events) : Prop where
  measI : ∀ j a, MeasurableSet (I j a)
  measT : ∀ j a, MeasurableSet (T j a)
  local_test : ∀ j ∈ scales ρ d.n, Count.Tests μ (6*radius j) (S.W (6*radius j)) (1/10) (G (radius j))
  record : ∀ j ∈ scales ρ d.n, ∀ a ∈ mesh S d ρ (radius j), ∀ X, RegularAxis X →
    X ∈ G (radius j) (countCentre S (radius j) a) →
    Counting.Evidence s.v d.H (6*radius j) (S.B (6*radius j)) (S.W (6*radius j)) s.C
      (countCentre S (radius j) a) X (rewards d.list) → X ∈ I j a
  fail : ∀ j ∈ scales ρ d.n, ∀ a ∈ mesh S d ρ (radius j),
    ExteriorPrice.alarm (crate S d s.D j a) σ (s.w/20) (T j a)

lemma nested_events {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N : Ω → Counts} {S : Scales} {v : ℝ → ℝ} {s : Schedule} {d : Data}
    {ρ q τ p t : ℝ} {K : ℝ≥0∞} {G : ℝ → Count.Centre → Set AxisZ}
    (hc : Clocks P N) (hS : S.Physical v) (k : ℕ) (hK : K < ∞)
    (hq : 0 < q) (hτ : 0 < τ) (hτK : 4*(τ*K.toReal) ≤ q^2) (hroom' : Room S d ρ t)
    (hcount : ∀ j ∈ scales ρ d.n,
      Count.Tests (clockLaw P N) (6*radius j) (S.W (6*radius j)) (1/10) (G (radius j)) ∧
        AtScale (clockLaw P N) S s.v s.C (radius j) (G (radius j)) K d)
    (hfail : ∀ j ∈ scales ρ d.n,
      ExteriorPrice.Calibrated.{u} S s.D (τ/2) (s.w/20) (1/100) p (radius j)) :
    let μ := clockLaw P N
    let b := cylinders S s.D
    ∃ I T, Signals μ S s d ρ (2*p) G I T ∧
      Nested μ (scales ρ d.n) k (2*(1+K.toReal)) q (fun j => mesh S d ρ (radius j))
        (b.first μ I) (b.child μ I T) (b.Out μ) := by
  intro μ b
  have hc' := Mix.ZeroTails.all_sticky hc
  have := Cell.stored_prob hc'
  have : IsProbabilityMeasure μ := by unfold μ clockLaw; dsimp; infer_instance
  have hK' : ENNReal.ofReal K.toReal = K := ENNReal.ofReal_toReal hK.ne
  have hK0 : 0 ≤ K.toReal := ENNReal.toReal_nonneg
  let D := s.D
  have hD : 30 ≤ D := s.margin
  let centres := fun j => mesh S d ρ (radius j)
  have hroom := fun j hj => (hroom' j hj).2.2
  choose! E hE using fun j hj => (hcount j hj).2
  have hT : ∀ j a, ∃ T : Set AxisZ, MeasurableSet T ∧
      (j ∈ scales ρ d.n → a ∈ centres j →
        ExteriorPrice.alarm (crate S d D j a) (2*p) (s.w/20) T ∧
          ExteriorPrice.small μ (crate S d D j a) τ T) := by
    intro j a
    by_cases hj : j ∈ scales ρ d.n ∧ a ∈ centres j
    swap
    · exact ⟨∅,MeasurableSet.empty,fun k₁ k₂ => absurd ⟨k₁,k₂⟩ hj⟩
    have hr := radius_pos j
    obtain ⟨T,hT,h'⟩ := ExteriorPrice.alerts hc hr (pow_pos (hS.pos _ hr) 2) hτ.le
      (hfail j hj.1) d (location S (radius j) a) (hroom j hj.1 a hj.2)
    exact ⟨T,hT,fun _ _ => h'⟩
  choose T mT hT using hT
  let I : ℕ → ℤ × ℤ → Set AxisZ := fun j a => if j ∈ scales ρ d.n then
    E j (countCentre S (radius j) a) ∩ G (radius j) (countCentre S (radius j) a) else ∅
  have hIj {j : ℕ} (hj : j ∈ scales ρ d.n) (a : ℤ × ℤ) : I j a =
      E j (countCentre S (radius j) a) ∩ G (radius j) (countCentre S (radius j) a) :=
    ite_eq_left hj
  have mI j a : MeasurableSet (I j a) := by
    by_cases hj : j ∈ scales ρ d.n
    · rw [hIj hj]
      exact ((hE j hj).1 _).1.inter ((hcount j hj).1 _).1
    · rw [show I j a = ∅ from ite_eq_right hj]
      exact MeasurableSet.empty
  have hl j a : b.lo j a ≤ b.hi j a := by
    have := radius_pos j
    change gridTime (radius j) a - 6*radius j ≤ gridTime (radius j) a + 6*radius j
    linarith
  -- The first moment.
  have first : ∀ j ∈ scales ρ d.n, ∑ a ∈ centres j, μ (I j a) ≤
      ENNReal.ofReal (2*(1+K.toReal)/2) := by
    intro j hj
    have hr := radius_pos j
    have k := (hE j hj).2 (centres j) 0 d.H univ (fun _ => 1) (hroom j hj) (fun a ha t i ht => by
      have h₁ := (hroom j hj a ha).low
      have h₂ := (hroom j hj a ha).high
      exact ⟨⟨by linarith [ht.1.1],by linarith [ht.1.2]⟩,mem_univ i⟩) measurable_const
      fun _ _ _ _ _ => rfl
    simp only [one_mul,lintegral_const,measure_univ,mul_one,← hIj hj] at k
    have mi a : Measurable ((I j a).indicator fun _ => (1:ℝ≥0∞)) :=
      measurable_const.indicator (mI j a)
    calc _ = ∫⁻ X, ∑ a ∈ centres j, (I j a).indicator (fun _ => (1:ℝ≥0∞)) X ∂μ := by
          rw [lintegral_finsetSum _ fun a _ => mi a]
          exact Finset.sum_congr rfl fun a _ => (lintegral_indicator_one (mI j a)).symm
      _ ≤ ∫⁻ X, 1 + (∑ a ∈ centres j, (I j a).indicator (fun _ => (1:ℝ≥0∞)) X) ^ 2 ∂μ :=
          lintegral_mono fun X => le_one_add_sq _
      _ ≤ 1 + K := by
          rw [lintegral_add_left measurable_const,lintegral_const,measure_univ,mul_one]
          exact add_le_add le_rfl k
      _ = _ := by
          rw [mul_div_cancel_left₀ _ two_ne_zero,ENNReal.ofReal_add zero_le_one hK0,hK',
            ENNReal.ofReal_one]
  -- The second moment.
  have second : ∀ j ∈ scales ρ d.n, ∀ j' ∈ scales ρ d.n, j' + k ≤ j → ∀ a ∈ centres j,
      ∀ g, Measurable g → b.Out μ j a g →
        ∫⁻ X, g X * (∑ a' ∈ (centres j').filter fun a' => b.In j' a' j a,
          (I j' a').indicator 1 X) ^ 2 ∂μ ≤ ENNReal.ofReal K.toReal * ∫⁻ X, g X ∂μ := by
    intro j hj j' hj' hjj a _ g hg hb
    have hr := radius_pos j'
    have hrr : radius j' ≤ radius j := radius_mono (by omega)
    have hW : 0 < S.W (radius j') := pow_pos (hS.pos _ hr) 2
    have hW6 : S.W (6*radius j') ≤ 6*S.W (radius j') := by
      have := Exchange.width_ratio hS ((hroom' j' hj').2.1) (show radius j' ≤ 6*radius j' by linarith)
      rwa [mul_div_cancel_right₀ _ hr.ne'] at this
    let g' := average μ (b.lo j a) (b.hi j a) (b.sites j a) g
    have he : g' =ᵐ[μ] g := blind_average hb
    have hoff : OffBox (b.lo j a + 3*radius j') (b.hi j a - 3*radius j') (b.sites j a) g' := by
      refine average_off μ (by linarith) ?_ (by linarith) Subset.rfl g
      change gridTime (radius j) a - 6*radius j + 3*radius j' ≤
        gridTime (radius j) a + 6*radius j - 3*radius j'
      linarith
    have k := (hE j' hj').2 ((centres j').filter fun a' => b.In j' a' j a) _ _ _ g'
      (fun a' ha' => hroom j' hj' a' (Finset.mem_filter.mp ha').1) (fun a' ha' t i ht => by
        obtain ⟨k₁,k₂,k₃⟩ := (Finset.mem_filter.mp ha').2
        change b.lo j a ≤ gridTime (radius j') a' - 6*radius j' at k₁
        change gridTime (radius j') a' + 6*radius j' ≤ b.hi j a at k₂
        obtain ⟨⟨t₁,t₂⟩,hi⟩ := ht
        change gridTime (radius j') a' - 3*radius j' ≤ t at t₁
        change t ≤ gridTime (radius j') a' - 3*radius j' + 6*radius j' at t₂
        refine ⟨⟨by linarith,by linarith⟩,k₃ ?_⟩
        change |(i:ℝ) - gridSite S (radius j') a'| ≤ 4*S.W (6*radius j') at hi
        change |(i:ℝ) - gridSite S (radius j') a'| ≤ D*S.W (radius j')
        nlinarith) (average_meas hg) hoff
    simp only [← hIj hj'] at k
    rw [hK']
    calc _ = ∫⁻ X, g' X * (∑ a' ∈ (centres j').filter fun a' => b.In j' a' j a,
            (I j' a').indicator (fun _ => (1:ℝ≥0∞)) X) ^ 2 ∂μ :=
          lintegral_congr_ae (he.mono fun X hX => by simp only [hX]; rfl)
      _ ≤ K * ∫⁻ X, g' X ∂μ := k
      _ = _ := by rw [lintegral_congr_ae he]
  refine ⟨I,T,⟨mI,mT,fun j hj => (hcount j hj).1,?_,fun j hj a ha => (hT j a hj ha).1⟩,?_⟩
  · intro j hj a _ X hX hG hEv
    rw [hIj hj]
    exact ⟨(((hE j hj).1 _).2 X hX).mpr hEv,hG⟩
  · exact nestedModelSupply 1 Ω P N (fun _ => full) hc' Index b (scales ρ d.n) k centres I T
      (2*(1+K.toReal)) τ K.toReal q hl mI mT (by positivity) hτ.le hK0 hq hτK first
      (fun j hj a ha => (hT j a hj ha).2) second

end TetrominoDeposition.Sh.Upright.Refill
