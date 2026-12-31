/-
Le Chen. T:sh-order, I10j, P:sh-bar-count V.3. Book, Chapters 16 and 20. Specialize the
all-layer estimate in the middle third and pay the four error terms. Adapted from Shells,
Interior.MiddleBound, Interior.MiddleScale.
-/
module

public import TetrominoDeposition.Sh.UprightInteriorProofControl

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped ENNReal NNReal

namespace TetrominoDeposition.Shells.Interior.BarIn

open Cell (AxisZ Tag)
open Variables (Scales Shape)
open Diameter

section MiddleBound

variable {Ω : Type*} [MeasurableSpace Ω] {a t y w b b₀ b₁ h δ speed d : ℝ}
  {k : ℕ} {J : Set ℤ}

lemma middle_bound (D : Data Ω) (hk : 0 < k) (ht : 0 < t) (hj : J.Finite)
    (hδ : 0 < δ) (hh : 0 < h) (h₀ : b ≤ b₀) (h₁ : b₀ ≤ b₁)
    (hc : D.law.real {ω | ¬ Controlled a t y w b₁ speed d J (D.read ω)} ≤ δ)
    (hl : ∀ u : ℝ, D.law.real {ω | ¬ Light u (u+t/8) speed d J (D.read ω) k} ≤ δ)
    (hn : Narrow D.μ (a+t/3) (t/3) b₀ h (δ/(2*(k:ℝ)*k)) J) :
    ∃ E, Reads (fun X => ¬ Covered (2*k*k) h (Mid a t y w b X)) E ∧
      D.μ.real E ≤ 4*δ := by
  obtain ⟨A,hm,ha,hp⟩ := cutEvent (middle_cuts a ht) D hn hk hδ hh hj speed d y w
  obtain ⟨E,he⟩ := covered_reads (2*k*k) h a t y w b
  refine ⟨E,he,?_⟩
  rw [D.transport hm] at ha
  rw [D.transport he.1]
  let F := {ω | ¬ Controlled a t y w b₁ speed d J (D.read ω)}
  let G (u : ℝ) := {ω | ¬ Light u (u+t/8) speed d J (D.read ω) k}
  have hu : D.law.real ((F ∪ {ω | D.read ω ∈ A}) ∪ (G (a+t/8) ∪ G (a+3*t/4))) ≤ 4*δ := by
    refine (measureReal_union_le _ _).trans ((add_le_add
      ((measureReal_union_le _ _).trans (add_le_add hc ha))
      ((measureReal_union_le _ _).trans (add_le_add (hl _) (hl _)))).trans ?_)
    linarith
  refine le_trans ?_ hu
  apply ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [D.support] with ω hω hE
  by_contra h
  obtain ⟨hF,hG⟩ := not_or.mp h
  have hf : Controlled a t y w b₁ speed d J (D.read ω) := not_not.mp (not_or.mp hF).1
  have H := hp _ (D.cut _ hω.1) hω.2 hω.1 (not_not.mp (not_or.mp hG).1)
    (not_not.mp (not_or.mp hG).2) (fun p hu => hf p (own_mono hu h₁)) (not_or.mp hF).2
  obtain ⟨f,hf⟩ := H
  refine (he.2 _ hω.1).mp hE ⟨f,?_⟩
  rintro _ ⟨p,hu,rfl⟩
  exact hf _ ⟨p,own_mono hu h₀,rfl⟩

end MiddleBound

section MiddleScale

open Filter MeasureTheory

variable {Ω : Type*} [MeasurableSpace Ω]

lemma middle_scale (D : Data Ω) (hc : ∀ K, 1 ≤ K → CenteredLayers D.μ D.S K)
    (C ρ ε : ℝ) (hC : 1 ≤ C) (hρ : 0 < ρ) (hε : 0 < ε) :
    ∃ b₀ : ℝ, 0 < b₀ ∧ ∀ᶠ t : ℝ in atTop, ∀ s : ℝ, ∀ y : ℤ,
      ∀ m : ℕ, ∀ ends : Fin m → ℤ × ℤ,
      (∀ i, (ends i).1 ∈ siteWindow y (C*D.W t) ∧
        (ends i).2 ∈ siteWindow y (C*D.W t)) →
        Uniform D.μ ε (Wide s (t/3) (b₀*D.B t) (ρ*D.W t/2) (.pairs ends)) := by
  have h := hc (C*3) (by linarith) (ρ/2) ε (half_pos hρ) hε
  obtain ⟨M,hM,hu⟩ := ((eventually_gt_atTop (0:ℕ)).and h).exists
  have hp := Real.rpow_pos_of_pos (Nat.cast_pos (α := ℝ) |>.mpr hM) (-(1:ℝ)/2)
  refine ⟨_,div_pos hp (by norm_num : (0:ℝ) < 3),?_⟩
  have hg : Tendsto (fun t : ℝ => t/3) atTop atTop := tendsto_id.atTop_div_const (by norm_num)
  filter_upwards [hg.eventually hu,hg.eventually (eventually_ge_atTop D.S.t₀)]
    with t ht hs s y m ends he
  have ht₀ : 0 < t/3 := zero_lt_one.trans_le (D.physical.t₀_ge.trans hs)
  have ht' : t/3 ≤ t := by linarith only [ht₀]
  have hr : t/(t/3) = 3 := by
    rw [div_eq_iff ht₀.ne']
    ring
  have hw : C*D.W t ≤ C*3*D.W (t/3) := by
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (zero_le_one.trans hC)
    simpa only [hr] using power_width_linear D.physical hs ht'
  have hf (i : ℤ) (hi : i ∈ siteWindow y (C*D.W t)) :
      i ∈ siteWindow y (C*3*D.W (t/3)) := le_trans hi hw
  have hb : D.B t ≤ 3*D.B (t/3) := by
    have hh := (D.physical.ratios _ _ hs ht').2.2
    rw [hr] at hh
    exact (div_le_iff₀ (D.physical.pos _ ht₀)).mp
      (hh.trans (by rw [Real.sqrt_le_iff]; norm_num))
  refine D.uniform_wide (ht s y m ends
    (fun i => ⟨hf _ (he i).1,hf _ (he i).2⟩)) ?_ ?_ hε.le le_rfl
  · linarith only [mul_le_mul_of_nonneg_left hb hp.le]
  · linarith only [mul_le_mul_of_nonneg_left (power_width_mono D.physical ht₀ ht') hρ.le]

end MiddleScale

end TetrominoDeposition.Shells.Interior.BarIn
