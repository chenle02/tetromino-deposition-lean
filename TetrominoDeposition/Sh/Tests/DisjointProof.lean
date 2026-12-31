/-
Le Chen. Chapter 20. Both exclusions on one scale. Adapted from
Cell.PowerReturnExclude.
-/
module

public import TetrominoDeposition.Sh.Tests.DisjointChance
public import TetrominoDeposition.Sh.Tests.DisjointFinite

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Sh.AnchorTest

open Graphical
open Cell (Window initialWindow moveWindow)

universe u

open Cell Shells Anchor CuttingPlanarity
open Function
open scoped Classical

namespace SquareBK

open Cell.Competition Cell.DisjCert

open Cell.Return

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {I : ℝ → ℝ}

/-- Clause 3: one path that earns v times its duration plus 3 b L. -/
theorem sq_exceeds_chance (h₀ : AnchorLaws.{u}) (hI : AnchorRate.{u} I)
    (h : Clocks P N) (s₀ : Time) (i : ℤ) {w L : ℕ} (hL : 1 ≤ L) {b : ℝ} (hb : 0 < b)
    (hv0 : 0 ≤ anchorSpeed P N 0) (hbL : 400 * anchorSpeed P N 0 ≤ b * L)
    (hK : ((2*(w:ℝ)+1) * ((L:ℝ)+1)^2)^2 ≤ Real.exp (0.11 * L * I b)) :
    P {ω | ∃ p, fast (N ω) (anchorSpeed P N 0) s₀ (L : Time) i w (3 * b * L) p} ≤
      ENNReal.ofReal (Real.exp (-(1.75 * L * I b))) := by
  refine (union_chance (places i w L) _
    (fun p hp => sq_place_chance h₀ hI h s₀ hL (g := 3 * b * L) (x := 2*b) (by linarith)
      (by linarith) hp) ?_).trans (ENNReal.ofReal_le_ofReal ?_)
  · have hquiet : ∀ᵐ ω ∂P, ∀ (j : ℕ) (y : ℤ), ¬ring (N ω) y (s₀+j) :=
      ae_all_iff.mpr fun j => ae_all_iff.mpr fun y => quiet_at h y _
    filter_upwards [(depth_and_good h).2,hquiet] with ω hω hq hmem
    obtain ⟨p,hp⟩ := hmem
    obtain ⟨r,hr,hs⟩ := round_cert hω hq hv0 hp
    refine ⟨r,hr,?_⟩
    have ho := (places_window hr).1
    exact (Int.le_ceil _).trans (cert_paid hω (by gcongr) hs)
  · have hL' : (0:ℝ) < L := by exact_mod_cast hL
    have hI0 : 0 ≤ I b := by
      have := hI.2.2.1 (mem_Ici.2 le_rfl) (mem_Ici.2 hb.le) hb.le
      rwa [hI.2.1] at this
    have h2 := rate_double hI.2.2.2.1 hI.2.1 hb
    have hK1 : (1:ℝ) ≤ (2*(w:ℝ)+1) * ((L:ℝ)+1)^2 := by
      have a : (1:ℝ) ≤ 2*(w:ℝ)+1 := by linarith [(Nat.cast_nonneg w : (0:ℝ) ≤ w)]
      have c : (1:ℝ) ≤ ((L:ℝ)+1)^2 := one_le_pow₀ (by linarith)
      exact one_le_mul_of_one_le_of_one_le a c
    calc ((places i w L).card : ℝ) * Real.exp (-(L * I (2*b)))
        ≤ Real.exp (0.11 * L * I b) * Real.exp (-(L * (2 * I b))) := by
          refine mul_le_mul ?_ (Real.exp_le_exp.2 (neg_le_neg
            (mul_le_mul_of_nonneg_left h2 hL'.le))) (Real.exp_pos _).le (Real.exp_pos _).le
          exact (places_card i w L).trans ((le_self_pow₀ hK1 (by norm_num)).trans hK)
      _ = Real.exp (0.11 * L * I b + -(L * (2 * I b))) := (Real.exp_add _ _).symm
      _ ≤ Real.exp (-(1.75 * L * I b)) := by
          refine Real.exp_le_exp.2 ?_
          nlinarith [mul_nonneg hL'.le hI0]

/-- Clause 2: two paths on disjoint launches, each earning v times its duration
plus 0.995 b L. -/
theorem sq_twice_chance
    (h₀ : AnchorLaws.{u}) (hI : AnchorRate.{u} I) (h : Clocks P N) (s₀ : Time) (i : ℤ) {w L : ℕ}
    (hL : 1 ≤ L) {b : ℝ} (hb : 0 < b) (hd : I (2*b) ≤ 8 * I b) (hv0 : 0 ≤ anchorSpeed P N 0) (hbL : 400 * anchorSpeed P N 0 ≤ b * L)
    (hK : ((2*(w:ℝ)+1) * ((L:ℝ)+1)^2)^2 ≤ Real.exp (0.11 * L * I b)) :
    P {ω | twoFast (N ω) (anchorSpeed P N 0) s₀ (L : Time) i w
        (0.995 * b * L)} ≤ ENNReal.ofReal (Real.exp (-(1.75 * L * I b))) := by
  obtain ⟨v,hve⟩ : ∃ v, v = anchorSpeed P N 0 := ⟨_,rfl⟩
  rw [← hve] at hbL hv0
  have hL' : (0:ℝ) < L := by exact_mod_cast hL
  -- the integer threshold of a place
  obtain ⟨z,hz⟩ : ∃ z : ℤ × ℕ × ℕ → ℤ,
      ∀ p, z p = ⌈v * ((p.2.2 - p.2.1 : ℕ) : ℝ) + (0.995 * b * L - 2*v)⌉ := ⟨_,fun _ => rfl⟩
  have one : ∀ p ∈ places i w L,
      P {ω | (z p : ℝ) ≤ PaidScore (N ω) full (s₀ + (p.2.1 : Time)) (s₀ + (p.2.2 : Time)) p.1} ≤
        ENNReal.ofReal (Real.exp (-(0.93 * L * I b))) := by
    intro p hp
    refine (measure_mono fun ω hω => ?_).trans ((sq_place_chance h₀ hI h s₀ hL (g := 0.995 * b * L)
      (x := 0.99*b) (by linarith) (by rw [← hve]; linarith) hp).trans
      (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)))
    · change _ ≤ _
      rw [← hve]
      refine le_trans ?_ (mem_ofPred.1 hω)
      rw [hz]
      exact Int.le_ceil _
    · have := mul_le_mul_of_nonneg_left (rate_below hI.2.2.2.1 hb hd) hL'.le
      linarith
  rw [← hve]
  refine (union_chance (places i w L ×ˢ places i w L)
    (fun p => {ω | ∃ S₁ S₂ : Finset Key, Disjoint S₁ S₂ ∧
      PaidCert (N ω) full p.1.1 (s₀ + (p.1.2.1 : Time)) (s₀ + (p.1.2.2 : Time)) (z p.1) S₁ ∧
      PaidCert (N ω) full p.2.1 (s₀ + (p.2.2.1 : Time)) (s₀ + (p.2.2.2 : Time)) (z p.2) S₂})
    (e := Real.exp (-(0.93 * L * I b)) * Real.exp (-(0.93 * L * I b)))
    (fun p hp => ?_) ?_).trans (ENNReal.ofReal_le_ofReal ?_)
  · obtain ⟨h₁,h₂⟩ := Finset.mem_product.1 hp
    have o₁ : s₀ + (p.1.2.1 : Time) ≤ s₀ + (p.1.2.2 : Time) := by
      have := (places_window h₁).1
      gcongr
    have o₂ : s₀ + (p.2.2.1 : Time) ≤ s₀ + (p.2.2.2 : Time) := by
      have := (places_window h₂).1
      gcongr
    refine (paidDisjoint 1 zero_lt_one p.1.1 p.2.1 _ _ _ _ o₁ o₂ (z p.1) (z p.2) Ω P N _ (marked h)).trans ?_
    rw [ENNReal.ofReal_mul (Real.exp_pos _).le]
    exact mul_le_mul' (one _ h₁) (one _ h₂)
  · have hquiet : ∀ᵐ ω ∂P, ∀ (j : ℕ) (y : ℤ), ¬ring (N ω) y (s₀+j) :=
      ae_all_iff.mpr fun j => ae_all_iff.mpr fun y => quiet_at h y _
    filter_upwards [(depth_and_good h).2,hquiet] with ω hω hq hmem
    obtain ⟨p,q,hdis,hp,hq'⟩ := hmem
    obtain ⟨r₁,h₁,C₁⟩ := round_cert hω hq hv0 hp
    obtain ⟨r₂,h₂,C₂⟩ := round_cert hω hq hv0 hq'
    refine ⟨(r₁,r₂),Finset.mem_product.mpr ⟨h₁,h₂⟩,_,_,hdis,?_,?_⟩
    · rw [hz]; exact C₁
    · rw [hz]; exact C₂
  · rw [Finset.card_product, Nat.cast_mul, ← Real.exp_add]
    have hc := places_card i w L
    have hcc : ((places i w L).card : ℝ) * (places i w L).card ≤ Real.exp (0.11 * L * I b) := by
      refine le_trans ?_ hK
      rw [sq]
      exact mul_le_mul hc hc (Nat.cast_nonneg _) (by positivity)
    refine (mul_le_mul_of_nonneg_right hcc (Real.exp_pos _).le).trans (le_of_eq ?_)
    rw [← Real.exp_add]
    congr 1
    ring

/-- Step D: clauses 2 and 3 with one constant, chosen before the gain, the width
and the clock space. The width is at most the length of the slab. -/
theorem sq_exclusions (h₁ : AnchorSpeedShape.{u})
    (h₀ : AnchorLaws.{u}) (hI : AnchorRate.{u} I) : ∃ C₁ : ℝ, 1 ≤ C₁ ∧ ∀ D : ℝ, 4 ≤ D → ∀ b : ℝ, 0 < b → b ≤ 1 →
      I (2*b) ≤ 8 * I b → ∀ w L : ℕ, (w:ℝ) ≤ L → C₁ * b^(-D) ≤ L → ∀ (s₀ : Time) (i : ℤ)
      (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : Ω → Counts), Clocks P N →
      P {ω | twoFast (N ω) (anchorSpeed P N 0) s₀ (L : Time) i w
          (0.995 * b * L)} ≤ ENNReal.ofReal (Real.exp (-(1.75 * L * I b))) ∧
      P {ω | ∃ p, fast (N ω) (anchorSpeed P N 0) s₀ (L : Time) i w (3 * b * L) p} ≤
        ENNReal.ofReal (Real.exp (-(1.75 * L * I b))) := by
  obtain ⟨_,c,_,_,_,hc,_,hlow⟩ := hI.2.2.2.2.1
  obtain ⟨V,hV⟩ := h₁
  obtain ⟨C₁,hC,hcount⟩ := count_absorb hc
  refine ⟨max C₁ (400*V 0),hC.trans (le_max_left _ _),
    fun D hD4 b hb hb1 hd w L hw hL s₀ i Ω _ P _ N h => ?_⟩
  have hpow : 0 < b^(-D) := by positivity
  have hv := (hV Ω P N h).2.2.2.2.2.2.2 0
  have e := congrFun (hV Ω P N h).1 0
  have hv0 : 0 ≤ anchorSpeed P N 0 := by rw [e]; linarith [abs_nonneg (0:ℝ)]
  obtain ⟨h1,_,hK⟩ := hcount D hD4 b hb hb1 w L hw
    ((mul_le_mul_of_nonneg_right (le_max_left _ _) hpow.le).trans hL)
  have hbL : 400 * anchorSpeed P N 0 ≤ b * L := by
    have hpow' : 1 ≤ b * b^(-D) := by
      rw [mul_comm, ← Real.rpow_add_one hb.ne']
      exact Real.one_le_rpow_of_pos_of_le_one_of_nonpos hb hb1 (by linarith)
    rw [e]
    have aux := mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_right (le_max_right _ _) hpow.le).trans hL) hb.le
    linarith only [aux,mul_le_mul_of_nonneg_left hpow' (show 0 ≤ 400 * V 0 by linarith)]
  have hK' := hK.trans (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (hlow b hb hb1).1
    (show (0:ℝ) ≤ 0.11 * L by positivity)))
  exact ⟨sq_twice_chance h₀ hI h s₀ i h1 hb hd hv0 hbL hK',
    sq_exceeds_chance h₀ hI h s₀ i h1 hb hv0 hbL hK'⟩

end SquareBK

end TetrominoDeposition.Sh.AnchorTest
