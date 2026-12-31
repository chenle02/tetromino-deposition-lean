/-
Le Chen. The proof of `MixedSupply` (L:mix-mixed), the mixed moment of
every stationary limit with constants common to all fractions 0 < α ≤ 1.
We subtract the comparison for a single starting point to cancel a common term. In this step we
follow the draft KPZ scaling for ballistic deposition directed by James Stephens, which relates it
to A conditional mean test for the directed landscape, a manuscript of the
FPP-fluctuations project.
-/
module

public import TetrominoDeposition.Mix.MixedSupplyTarget
public import TetrominoDeposition.Mix.Subtract.Transfer

@[expose] public section
noncomputable section

open MeasureTheory Set ProbabilityTheory

namespace TetrominoDeposition.Mix

open Ages (Diagram repin)
open Gaussian.Transfer
open Graphical (Profile)
open Subtract

/-- **L:mix-mixed.** The flat bound is taken at the age u^(1+ζ). The scale there exceeds √m by the
power m^(ζa)/2, so the common clocks carry the bound to the stationary law. -/
theorem mixedSupply.{v} : MixedSupply.{v} := by
  intro hs hr ho hp hg _ hw
  obtain ⟨ζ, β, C, m₀, hζ, hβ, hβ4, hC, hm₀, flat⟩ := flat_bound hs hr ho hw
  obtain ⟨c, q, s₁, hc, hq, hs₁, scale⟩ := hs
  obtain ⟨a, s₂, ha, hs₂, ratio⟩ := hr
  obtain ⟨O, hO⟩ := ho
  obtain ⟨U, hU⟩ := hp
  obtain ⟨J, s₃, hJ, hs₃, grad⟩ := hg
  let K : ℝ := max (U 4) 1
  let L : ℝ := max (O 4) 1
  have hK : 0 < K := zero_lt_one.trans_le (le_max_right _ _)
  have hL : 0 < L := zero_lt_one.trans_le (le_max_right _ _)
  let ε : ℝ := ζ * a
  have hε : 0 < ε := mul_pos hζ ha
  let δ : ℝ := min β (ε/3)
  have hd : 0 < δ := lt_min hβ (by positivity)
  let M : ℕ := max m₀ (max ⌈s₁⌉₊ (max ⌈s₂⌉₊ ⌈s₃⌉₊))
  let B : ℝ := 2*J/(1/2) + 4*(K+L) + C
  have hB : 0 < B := by positivity
  refine ⟨δ, max B ((1+K*(M:ℝ)) * (M:ℝ)^δ), hd, (min_le_left _ _).trans (by linarith),
    lt_max_of_lt_left hB, ?_⟩
  intro S _ X ν hν
  have : IsProbabilityMeasure ν := hν.1
  obtain ⟨inv, upper⟩ := hU S X ν hν
  have pow4 (m : ℕ) : (m:ℝ) ^ (((4:ℕ):ℝ) / 2) = (m:ℝ) ^ 2 := by
    rw [show ((4:ℕ):ℝ) / 2 = ((2:ℕ):ℝ) by norm_num, Real.rpow_natCast]
  have h4 (m : ℕ) (hm : 1 ≤ m) : Fourth ν id m K := by
    obtain ⟨i, b⟩ := upper 4 m 0 (by norm_num) hm
    rw [pow4] at b
    exact ⟨aemeasurable_id, i, b.trans (by gcongr; exact le_max_left _ _)⟩
  refine mixedBound_of_large hν.2.1 (fun i => ⟨(inv.1 i).1, (inv.1 i).2.1⟩) hK hd h4 ?_
  intro m hM hm T
  simp only [M, max_le_iff, Nat.ceil_le] at hM
  obtain ⟨M0, M1, M2, M3⟩ := hM
  obtain ⟨u, A, -, mu, hA, hAm, bound⟩ := flat S X m M0
  have mR : (1:ℝ) ≤ m := by exact_mod_cast hm
  have muR : (m:ℝ) ≤ u := by exact_mod_cast mu
  have uR : (1:ℝ) ≤ u := mR.trans muR
  have u0 : (0:ℝ) < u := zero_lt_one.trans_le uR
  set r : ℝ := (u:ℝ) ^ (1+ζ) with hrdef
  have ur : (u:ℝ) ≤ r := by
    simpa using Real.rpow_le_rpow_of_exponent_le uR (by linarith : (1:ℝ) ≤ 1+ζ)
  obtain ⟨D, hD, -⟩ := (scale S X r (by linarith)).1
  have A0 : 0 < A := zero_lt_one.trans_le hA.1
  have D0 : 0 < D := zero_lt_one.trans_le hD.1
  have big : 1/2 * Real.sqrt m * (m:ℝ) ^ ε ≤ D := by
    have h1 := (ratio S X u r A D (by linarith) ur hA hD).1
    have h2 : r / u = (u:ℝ) ^ ζ := by
      rw [hrdef, Real.rpow_add u0, Real.rpow_one]; field_simp
    rw [h2, ← Real.rpow_mul u0.le, le_div_iff₀ A0] at h1
    have h3 : (m:ℝ) ^ ε ≤ (u:ℝ) ^ (ζ * a) :=
      Real.rpow_le_rpow (by linarith) muR hε.le
    have h4 : Real.sqrt m ≤ A := Real.sqrt_le_iff.2 ⟨A0.le, hAm⟩
    calc 1/2 * Real.sqrt m * (m:ℝ) ^ ε = (m:ℝ) ^ ε / 2 * Real.sqrt m := by ring
      _ ≤ (u:ℝ) ^ (ζ * a) / 2 * A := by gcongr
      _ ≤ D := h1
  have r0 : 0 ≤ r := by linarith
  obtain ⟨law, -⟩ := inv.2 r r0
  have snd : HasLaw Prod.snd X.law (ν.prod X.law) := measurePreserving_snd.hasLaw
  have hF : Fourth X.law (flatAt X r) m L := by
    obtain ⟨i, b⟩ := hO S X r r0 4 m 0 (by norm_num) hm
    rw [pow4] at b
    exact ⟨AEMeasurable.of_eval fun i => flat_ae X r i, i,
      b.trans (by gcongr; exact le_max_left _ _)⟩
  have jumps (i : ℤ) :
      Integrable (fun z => jump (repin (X.evolve r z.1 z.2)) (flatAt X r z.2) i) (ν.prod X.law) ∧
        ∫ z, jump (repin (X.evolve r z.1 z.2)) (flatAt X r z.2) i ∂ν.prod X.law ≤ J / D := by
    obtain ⟨h1, h2⟩ := grad S X ν r D hν (by linarith) hD i
    have e : (fun z : Profile ℝ × S =>
        jump (repin (X.evolve r z.1 z.2)) (flatAt X r z.2) i) = fun z =>
          |(X.evolve r z.1 z.2 (i+1) - X.evolve r z.1 z.2 i) -
            (X.score 0 r 0 (i+1) z.2 - X.score 0 r 0 i z.2)| := by
      funext z
      simp only [jump, repin, flatAt, sub_sub_sub_cancel_right]
    rw [e]
    exact ⟨h1.abs, h2⟩
  have fl : |∫ z, T.prod (flatAt X r z.2) ∂ν.prod X.law| ≤ C * (m:ℝ) ^ (1-β) := by
    have := snd.integral_comp (T.integrable hF).aestronglyMeasurable
    rw [show (∫ z, T.prod (flatAt X r z.2) ∂ν.prod X.law) = ∫ ω, T.prod (flatAt X r ω) ∂X.law
      from this]
    exact bound T
  have key := transfer_cost hm hJ hK hL hC hd (min_le_left β (ε/3)) (min_le_right β (ε/3)) big
    ((h4 m hm).pull law) (hF.pull snd) jumps T fl
  have back := law.integral_comp (f := T.prod) (T.integrable (h4 m hm)).aestronglyMeasurable
  rw [← back]
  exact key

end TetrominoDeposition.Mix
