/-
Le Chen. Proof of `FractionLimits`, step 6: on fixed clocks the scores at finitely many slopes and
sites converge jointly in law as the fraction converges in [0,1].
-/
module

public import TetrominoDeposition.Mix.Frac.Words
public import TetrominoDeposition.Mix.Frac.GridLimit

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Mix.Frac

open Graphical Cell

variable {n : Counts} {s : Time} {m : ℕ}

/-- The scores are one continuous function of the reward and of the increments on one grid. The
grid and the function depend on the clocks, not on the noise. -/
theorem scores_grid (hn : good n) (hq : ∀ i, ¬ ring n i s) (v : Fin m → ℝ) (y : Fin m → ℤ) :
    ∃ (σ : ℕ → Time) (S : Finset (ℤ × ℕ)) (G : ℝ × (S → ℝ) → Fin m → ℝ), Monotone σ ∧
      Continuous G ∧ ∀ (w : Noise) (r : ℝ), (∀ i, leftLim (w i) s = w i s) →
        (∀ j l, collect leftLim readAt 0 s l (y j) n w s =
          collect readAt readAt 0 s l (y j) n w s) →
        (fun j => value r n w (v j) (y j) s) = G (r, fun p => step σ w p) := by
  classical
  have hf (j : Fin m) := words_finite (y := y j) hn hq
  let A : Fin m → Finset (List ℤ) := fun j => (hf j).1.toFinset
  have hA (j : Fin m) (l : List ℤ) : l ∈ A j ↔ l ∈ words n (y j) s := (hf j).1.mem_toFinset
  have ne (j : Fin m) : (A j).Nonempty := (hf j).1.toFinset_nonempty.mpr (hf j).2
  obtain ⟨σ,J,M,hσ,hg⟩ := common_grid (Finset.univ.sigma A)
    (fun k w => collect readAt readAt 0 s k.2 (y k.1) n w s) (fun k hk => by
      have hk := (hA _ _).mp (Finset.mem_sigma.mp hk).2
      obtain ⟨K,τ,i,h1,-,-,h2⟩ := collect_tiles hn.1 bot_le le_rfl hk
      exact ⟨K,τ,i,h1,h2⟩)
  choose! c hc using hg
  refine ⟨σ,J ×ˢ Finset.range M,fun x j => (A j).sup' (ne j) fun l =>
    ∑ p : ↥(J ×ˢ Finset.range M), c ⟨j,l⟩ p * x.2 p + x.1 * l.count 0 + v j * (l.sum : ℝ),
    hσ,?_,fun w r hl hw => funext fun j => ?_⟩
  · refine continuous_pi fun j => Continuous.finset_sup'_apply (ne j) fun l _ => ?_
    fun_prop
  · rw [value_eq hn.1 hq hl (hw j) (hA j) (ne j)]
    refine Finset.sup'_congr _ rfl fun l hl => ?_
    have e := hc ⟨j,l⟩ (Finset.mem_sigma.mpr ⟨Finset.mem_univ _,hl⟩) w
    dsimp only at e
    rw [reward, e,
      ← Finset.sum_coe_sort (J ×ˢ Finset.range M) fun p => c ⟨j,l⟩ p * step σ w p]

/-- At a fixed time the noise has no jump, at any site and at the end of any word. -/
lemma noise_quiet {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {a : ℝ}
    {N : Ω → Counts} {W : Ω → Noise} (h : CentredNoise a P N W) (n : Counts) (s : Time)
    (y : Fin m → ℤ) : ∀ᵐ ω ∂P, (∀ i, leftLim (W ω i) s = W ω i s) ∧
      ∀ j l, collect leftLim readAt 0 s l (y j) n (W ω) s =
        collect readAt readAt 0 s l (y j) n (W ω) s :=
  (ae_all_iff.mpr fun i => noise_left h i s).and
    (ae_all_iff.mpr fun j => ae_all_iff.mpr fun l => collect_left h n l (y j) s)

variable {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)] {P : ∀ k, Measure (Ω k)}
  [∀ k, IsProbabilityMeasure (P k)] {N : ∀ k, Ω k → Counts} {W : ∀ k, Ω k → Noise} {a : ℕ → ℝ}
  {Ω' : Type*} [MeasurableSpace Ω'] {Q : Measure Ω'} [IsProbabilityMeasure Q] {N' : Ω' → Counts}
  {W' : Ω' → Noise} {b : ℝ}

/-- The limit on fixed clocks n, for bounded continuous functions of the scores. -/
theorem clocks_limit (h0 : ∀ k, 0 ≤ a k) (h1 : ∀ k, a k ≤ 1) (hab : Tendsto a atTop (𝓝 b))
    (h : ∀ k, MixNoise (a k) (P k) (N k) (W k)) (h' : MixNoise b Q N' W') (hn : good n)
    (hq : ∀ i, ¬ ring n i s) (v : Fin m → ℝ) (y : Fin m → ℤ) {F : (Fin m → ℝ) → ℝ}
    (hF : Continuous F) {C : ℝ} (hC : ∀ x, |F x| ≤ C) :
    Tendsto (fun k => ∫ ω, F (fun j => value √(a k) n (W k ω) (v j) (y j) s) ∂P k) atTop
      (𝓝 (∫ ω, F (fun j => value √b n (W' ω) (v j) (y j) s) ∂Q)) := by
  obtain ⟨σ,S,G,hσ,hG,use⟩ := scores_grid hn hq v y
  refine ((grid_limit h0 h1 hab h h' hσ S (hF.comp hG) fun x => hC (G x)).congr
    fun k => ?_).trans_eq (congrArg 𝓝 ?_)
  · refine integral_congr_ae ?_
    filter_upwards [noise_quiet (h k).toCentredNoise n s y] with ω hω
    exact congrArg F (use _ _ hω.1 hω.2).symm
  · refine integral_congr_ae ?_
    filter_upwards [noise_quiet h'.toCentredNoise n s y] with ω hω
    exact congrArg F (use _ _ hω.1 hω.2).symm

end TetrominoDeposition.Mix.Frac
