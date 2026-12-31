/-
Le Chen. T:sh-order, SQ3 unit W2. The normalized blocks of the evolved profile and of the flat
anchors, on the same clocks. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.Adjacent.Flat
public import TetrominoDeposition.Sh.Adjacent.Confine
public import TetrominoDeposition.Sh.AnchorWalkClosure
public import TetrominoDeposition.Cell.SquareBlocksClosure

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter

namespace TetrominoDeposition.Sh.Adjacent

open Graphical Endgame Cell.BlockCompareProof
open Ages (repin)
open Transfer (flatField)

universe u

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {σ : Gaussian.Law} {b : ℝ → ℝ} {C : ℝ → ℝ} {A t₀ : ℝ}

/-- The eighth moment of a flat block. -/
lemma flat_block (hC : AnchorFlatMoments.{u} C) (hN : Clocks P N) {t : Time} (ht : 0 < t)
    {l : ℕ} (hl : 1 ≤ l) (y : ℤ) :
    Integrable (fun ω => |(flatField N t ω (y + l) - flatField N t ω y) / √(l : ℝ)| ^ 8) P ∧
      (∫ ω, |(flatField N t ω (y + l) - flatField N t ω y) / √(l : ℝ)| ^ 8 ∂P) ≤
        C (8 : ℕ) ^ ((8 : ℕ) : ℝ) := by
  have s0 : 0 < √(l : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hl)
  obtain ⟨h1, h2⟩ := eighth_div s0 (flat_moments hC hN ht 8 (by norm_num) y l hl)
  have e : (fun ω => |(anchorScore N t 0 (y + l) ω - anchorScore N t 0 y ω) / √(l : ℝ)| ^ 8)
      =ᵐ[P] fun ω => |(flatField N t ω (y + l) - flatField N t ω y) / √(l : ℝ)| ^ 8 := by
    filter_upwards [(depth_and_good hN).2] with ω hω
    simp only [anchorScore, Transfer.flat_score hω, flatField]
  exact ⟨h1.congr e, (integral_congr_ae e).symm.trans_le h2⟩

/-- The block of the evolved profile. -/
def evolved (N : Ω → Counts) (t : Time) (l : ℕ) (x : ℤ) (j : ℕ) (z : Profile ℝ × Ω) : ℝ :=
  Gaussian.increment l x j (repin (run 1 (N z.2) full 0 z.1 t))

def flatBlock (N : Ω → Counts) (t : Time) (l : ℕ) (y : ℤ) (ω : Ω) : ℝ :=
  (flatField N t ω (y + l) - flatField N t ω y) / √(l : ℝ)

/-- The squares of the two blocks differ by at most (√l/b(t))^(1/7) in second norm. -/
lemma block_squares {c : ℝ} (hP : AnchorProfileMoments.{u} c C) (hF : AnchorFlatMoments.{u} C)
    (hσ : AnchorProfile.{u} σ) (hA : 0 < A)
    (hb : ∀ N' : Ω → Counts, Clocks P N' → AnchorGradientBound P N' σ b A t₀)
    (hN : Clocks P N) {t : Time} (ht : 0 < t) (h0 : t₀ ≤ t) (hB : 0 < b t) {l : ℕ} (hl : 1 ≤ l)
    (x : ℤ) (j : ℕ) :
    let D := fun z : Profile ℝ × Ω =>
      evolved N t l x j z ^ 2 - flatBlock N t l (x + (j : ℤ) * l) z.2 ^ 2
    MemLp D 2 (σ.prod P) ∧ (∫ z, D z ^ 2 ∂σ.prod P) ≤ A ^ ((2 : ℝ) / 7) *
      (256 * max (C (8 : ℕ) ^ ((8 : ℕ) : ℝ)) 1) * (√(l : ℝ) / b t) ^ ((2 : ℝ) / 7) := by
  intro D
  have _ := hσ.1.1
  set K := max (C (8 : ℕ) ^ ((8 : ℕ) : ℝ)) 1 with hK
  have k1 : C (8 : ℕ) ^ ((8 : ℕ) : ℝ) ≤ K := le_max_left _ _
  have k2 : 1 ≤ K := le_max_right _ _
  have s0 : 0 < √(l : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hl)
  set y := x + (j : ℤ) * l with hy
  have law := hσ.1.2.2.2.2.2 Ω P N hN t
  have snd : HasLaw Prod.snd P (σ.prod P) := measurePreserving_snd.hasLaw
  let G := fun z : Profile ℝ × Ω => repin (run 1 (N z.2) full 0 z.1 t)
  let H := fun z : Profile ℝ × Ω => flatField N t z.2
  have mG (i : ℤ) : AEMeasurable (fun z => G z i) (σ.prod P) :=
    (measurable_pi_apply i).comp_aemeasurable law.aemeasurable
  have mH (i : ℤ) : AEMeasurable (fun z => H z i) (σ.prod P) :=
    (((measurable_pi_apply i).comp (Transfer.measurable_flat hN.1 t)).comp
      measurable_snd).aemeasurable
  let Z := fun z => (G z (y + l) - G z y) / √(l : ℝ)
  let F := fun z => (H z (y + l) - H z y) / √(l : ℝ)
  have mZ : AEMeasurable Z (σ.prod P) := ((mG _).sub (mG _)).div_const _
  have mF : AEMeasurable F (σ.prod P) := ((mH _).sub (mH _)).div_const _
  have hZ : Integrable (fun z => |Z z| ^ 8) (σ.prod P) ∧
      (∫ z, |Z z| ^ 8 ∂σ.prod P) ≤ K := by
    have h := moment_pull law (hσ.moments hP 8 (by norm_num) y l hl)
    obtain ⟨h1, h2⟩ := eighth_div s0 h
    exact ⟨h1, h2.trans k1⟩
  have hF' : Integrable (fun z => |F z| ^ 8) (σ.prod P) ∧
      (∫ z, |F z| ^ 8 ∂σ.prod P) ≤ K := by
    obtain ⟨h1, h2⟩ := flat_block hF hN ht hl y
    exact ⟨snd.integrable_comp h1,
      (snd.integral_comp h1.aestronglyMeasurable).trans_le (h2.trans k1)⟩
  have hU := block_first (P := σ.prod P) (W := fun i z => G z i - H z i) (b := A / b t) l hl y
    fun i => by
      obtain ⟨h1, h2⟩ := Transfer.all_bonds hN hσ.1 hb t h0 i
      have e (z : Profile ℝ × Ω) : G z (i + 1) - H z (i + 1) - (G z i - H z i) =
          (G z (i + 1) - G z i) - (H z (i + 1) - H z i) := by ring
      simp only [e]
      refine ⟨(integrable_norm_iff ?_).1 h1, h2⟩
      exact (((mG _).sub (mG _)).sub ((mH _).sub (mH _))).aestronglyMeasurable
  have eU (z : Profile ℝ × Ω) :
      (G z (y + l) - H z (y + l) - (G z y - H z y)) / √(l : ℝ) = Z z + -F z := by
    simp only [Z, F]; ring
  simp only [eU] at hU
  have nF : Integrable (fun z => |-F z| ^ 8) (σ.prod P) ∧
      (∫ z, |-F z| ^ 8 ∂σ.prod P) ≤ K := by simpa only [abs_neg] using hF'
  have hm := eighth_add mZ.aestronglyMeasurable mF.neg.aestronglyMeasurable hZ.1 hZ.2 nF.1 nF.2
  have hp := eighth_add mZ.aestronglyMeasurable mF.aestronglyMeasurable hZ.1 hZ.2 hF'.1 hF'.2
  have h := product_bound (show 0 < √(l : ℝ) * (A / b t) by positivity)
    (show 1 ≤ 256 * K by linarith) (mZ.add mF.neg).aestronglyMeasurable
    (mZ.add mF).aestronglyMeasurable hU.1 hU.2 hm.1 hm.2 hp.1 hp.2
  have eD (z : Profile ℝ × Ω) : (Z z + -F z) * (Z z + F z) = D z := by
    have a : evolved N t l x j z = Z z := rfl
    have b : flatBlock N t l (x + (j : ℤ) * l) z.2 = F z := rfl
    simp only [D, a, b]; ring
  simp only [Pi.add_apply, Pi.neg_apply, eD] at h
  refine ⟨h.1, h.2.trans_eq ?_⟩
  rw [show √(l : ℝ) * (A / b t) = A * (√(l : ℝ) / b t) by ring,
    Real.mul_rpow hA.le (by positivity)]
  ring

end TetrominoDeposition.Sh.Adjacent
