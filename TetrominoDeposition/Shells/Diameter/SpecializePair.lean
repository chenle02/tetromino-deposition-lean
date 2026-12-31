/-
Le Chen. Fix the number of coarse pieces first and then take the duration large. Book,
Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Diameter.Estimates
public import TetrominoDeposition.Shells.Diameter.Data

@[expose] public section
noncomputable section

open Set Filter MeasureTheory

namespace TetrominoDeposition.Shells.Diameter

variable {Ω : Type*} [MeasurableSpace Ω] (D : Data Ω) {K d : ℝ}

lemma Data.pair_estimates (h : Family D.μ D.S K)
    (hd : d ∈ Ioo (0:ℝ) (min D.S.a (1/4))) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ M : ℕ in atTop, ∀ᶠ T : ℝ in atTop,
      let s := T/M
      D.S.t₀ ≤ s ∧ ∀ a : ℝ, ∀ m : ℕ, ∀ ends : Fin m → ℤ × ℤ,
        (Layout.pairs ends).fits 0 (K*D.W T) →
        Uniform D.μ (C*(M:ℝ)^(-meshExponent D.S d))
          (Wide a T (D.B s) ((M:ℝ)^(-meshExponent D.S d)*D.W T) (.pairs ends)) ∧
        ∀ c ∈ Icc (before a) (after (a+T)), IsLayer none c →
          Uniform D.μ (C*(M:ℝ)^(-cutExponent D.S d))
            (WideAt a T (D.B s) ((M:ℝ)^d*D.W s) c (.pairs ends)) := by
  obtain ⟨C,t₀,hC,ht,hM⟩ := h 1 le_rfl d hd
  refine ⟨C,zero_lt_one.trans_le hC,?_⟩
  filter_upwards [eventually_gt_atTop 0,tendsto_natCast_atTop_atTop.eventually hM] with M h₀ h'
  have hp : (0:ℝ) < M := Nat.cast_pos.mpr h₀
  filter_upwards [eventually_ge_atTop (max t₀ (M:ℝ)*M)] with T hT
  obtain ⟨hl,hu⟩ := max_le_iff.mp ((le_div_iff₀ hp).mpr hT)
  refine ⟨ht.trans hl,?_⟩
  intro a m ends hf
  have he := h' _ hl hu a m (.pairs ends)
  rw [div_mul_cancel₀ _ hp.ne'] at he
  exact (he hf).2

lemma Data.pair_cut (h : Family D.μ D.S K) : PairCut D.μ D.S K := by
  intro d hd
  obtain ⟨C,hC,hM⟩ := D.pair_estimates h hd
  refine ⟨C,hC,?_⟩
  filter_upwards [hM] with M hm
  filter_upwards [hm] with T ht
  intro s a c hc hc' m ends hf
  exact (ht.2 a m ends hf).2 c hc hc'

end TetrominoDeposition.Shells.Diameter
