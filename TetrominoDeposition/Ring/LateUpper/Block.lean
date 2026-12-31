/-
Le Chen. One block replaced on the doubled product, and the assembly on it. Book, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.LateUpper.Doob
public import TetrominoDeposition.Ring.LateUpper.Cuts
public import TetrominoDeposition.Ring.BlockReplace.Target

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory

namespace TetrominoDeposition.Ring

open Graphical Lift BlockReplace

attribute [local instance] Lift.wordSpace Lift.wordSingleton

namespace LateUpper

variable {L : ℕ} [NeZero L] {k : ℕ}

/-- The readout of the word of a block vector. -/
def readWord (z : Option (ZMod L)) (w : Fin k → List (Letter L)) : ℝ :=
  readout z (run (List.ofFn w).flatten 0)

lemma readWord_mix_succ (z : Option (ZMod L)) (i : Fin k) (w x : Fin k → List (Letter L)) :
    readWord z (mix (i.val + 1) w x) = BlockReplace.height z (pre i w) (w i) (post i x) := by
  simp only [readWord, BlockReplace.height, flatten_mix_succ, run_append]

lemma readWord_mix (z : Option (ZMod L)) (i : Fin k) (w x : Fin k → List (Letter L)) :
    readWord z (mix i w x) = BlockReplace.height z (pre i w) (x i) (post i x) := by
  simp only [readWord, BlockReplace.height, flatten_mix, run_append]

omit [NeZero L] in
lemma fits_flatten {x : Fin k → List (Letter L)} (h : ∀ j, Fits (x j)) :
    Fits (List.ofFn x).flatten := by
  intro a ha
  rw [List.mem_flatten] at ha
  obtain ⟨l, hl, ha⟩ := ha
  rw [List.mem_ofFn] at hl
  obtain ⟨j, rfl⟩ := hl
  exact h j a ha

omit [NeZero L] in
lemma fits_sublist {w v : List (Letter L)} (h : v.Sublist w) (hw : Fits w) : Fits v :=
  fun a ha => hw a (h.subset ha)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Q : Measure (Fin k → List (Letter L))} [IsProbabilityMeasure Q]
  {W : Ω → Fin k → List (Letter L)}

omit [IsProbabilityMeasure P] in
/-- 5I on the doubled product: the gap at block i has fourth norm at most 4M,
and the readout with block i from the first copy is integrable. -/
lemma block_gap (hBR : BlockReplace.{0}) (z : Option (ZMod L)) (hW : MeasurePreserving W P Q)
    (hfit : ∀ ω j, Fits (W ω j))
    (hlen : Integrable (fun ω => ((List.ofFn (W ω)).flatten.length : ℝ)) P)
    (i : Fin k) (c M : ℝ)
    (hR : MemLp (fun ω => Passages.flatRange (pre i (W ω))) 4 P ∧
      lpNorm (fun ω => Passages.flatRange (pre i (W ω))) 4 P ≤ M)
    (hD : MemLp (fun ω => Passages.cost (W ω i) c) 4 P ∧
      lpNorm (fun ω => Passages.cost (W ω i) c) 4 P ≤ M) :
    Integrable (fun p : (Fin k → List (Letter L)) × (Fin k → List (Letter L)) =>
        readWord z (mix (i.val + 1) p.1 p.2)) (Q.prod Q) ∧
      MemLp (gap (readWord z) i) 4 (Q.prod Q) ∧ lpNorm (gap (readWord z) i) 4 (Q.prod Q) ≤ 4 * M := by
  obtain ⟨-, -, hprob⟩ := hBR L z c
  have hfitQ : ∀ᵐ x ∂Q, ∀ j, Fits (x j) := by
    rw [← hW.map_eq]
    exact (ae_map_iff hW.measurable.aemeasurable (Set.to_countable _).measurableSet).2
      (Filter.Eventually.of_forall fun ω => hfit ω)
  have hf1 : ∀ᵐ p ∂(Q.prod Q), ∀ j, Fits (p.1 j) :=
    measurePreserving_fst.quasiMeasurePreserving.ae hfitQ
  have hf2 : ∀ᵐ p ∂(Q.prod Q), ∀ j, Fits (p.2 j) :=
    measurePreserving_snd.quasiMeasurePreserving.ae hfitQ
  have hℓ : Integrable (fun x : Fin k → List (Letter L) => ((List.ofFn x).flatten.length : ℝ)) Q :=
    (hW.integrable_comp (measurable_of_countable _).aestronglyMeasurable).1 hlen
  have hℓ1 := (measurePreserving_fst (μ := Q) (ν := Q)).integrable_comp
    (measurable_of_countable _).aestronglyMeasurable |>.2 hℓ
  have hℓ2 := (measurePreserving_snd (μ := Q) (ν := Q)).integrable_comp
    (measurable_of_countable _).aestronglyMeasurable |>.2 hℓ
  -- the four bounds transferred to the doubled product
  have tr : ∀ (g : List (Letter L) → ℝ) (f : (Fin k → List (Letter L)) → List (Letter L)),
      (MemLp (fun ω => g (f (W ω))) 4 P ∧ lpNorm (fun ω => g (f (W ω))) 4 P ≤ M) →
      (MemLp (fun p : (Fin k → List (Letter L)) × (Fin k → List (Letter L)) => g (f p.1)) 4
          (Q.prod Q) ∧ lpNorm (fun p : (Fin k → List (Letter L)) × (Fin k → List (Letter L)) =>
            g (f p.1)) 4 (Q.prod Q) ≤ M) ∧
      (MemLp (fun p : (Fin k → List (Letter L)) × (Fin k → List (Letter L)) => g (f p.2)) 4
          (Q.prod Q) ∧ lpNorm (fun p : (Fin k → List (Letter L)) × (Fin k → List (Letter L)) =>
            g (f p.2)) 4 (Q.prod Q) ≤ M) := by
    intro g f h
    have hq := lp_comp hW (measurable_of_countable (g ∘ f)).aestronglyMeasurable 4
    have h1 := lp_comp (measurePreserving_fst (μ := Q) (ν := Q))
      (measurable_of_countable (g ∘ f)).aestronglyMeasurable 4
    have h2 := lp_comp (measurePreserving_snd (μ := Q) (ν := Q))
      (measurable_of_countable (g ∘ f)).aestronglyMeasurable 4
    have hQm : MemLp (g ∘ f) 4 Q := hq.1.1 h.1
    have hQl : lpNorm (g ∘ f) 4 Q ≤ M := hq.2 ▸ h.2
    exact ⟨⟨h1.1.2 hQm, h1.2 ▸ hQl⟩, ⟨h2.1.2 hQm, h2.2 ▸ hQl⟩⟩
  have hRp := (tr Passages.flatRange (pre i) hR).1
  have hDp := tr (fun w => Passages.cost w c) (fun x => x i) hD
  have key := hprob ((Fin k → List (Letter L)) × (Fin k → List (Letter L))) (Q.prod Q)
    (fun p => pre i p.1) (fun p => p.1 i) (fun p => p.2 i) (fun p => post i p.2) M
    (measurable_of_countable _) (measurable_of_countable _) (measurable_of_countable _)
    (measurable_of_countable _)
    (by filter_upwards [hf1] with p hp using fits_sublist (pre_sublist i p.1) (fits_flatten hp))
    (by filter_upwards [hf1] with p hp using hp i)
    (by filter_upwards [hf2] with p hp using hp i)
    (by filter_upwards [hf2] with p hp using fits_sublist (post_sublist i p.2) (fits_flatten hp))
    (hℓ1.mono' (measurable_of_countable _).aestronglyMeasurable
      (Filter.Eventually.of_forall fun p => by
        rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
        simp only [Function.comp]
        exact_mod_cast (pre_sublist i p.1).length_le))
    (hℓ2.mono' (measurable_of_countable _).aestronglyMeasurable
      (Filter.Eventually.of_forall fun p => by
        rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
        simp only [Function.comp]
        exact_mod_cast (post_sublist i p.2).length_le))
    hRp.1 hRp.2 hDp.1.1 hDp.1.2 hDp.2.1 hDp.2.2
  obtain ⟨hQi, hFm, -, hGm, hGl⟩ := key
  have eF : (fun p : (Fin k → List (Letter L)) × (Fin k → List (Letter L)) =>
      readWord z (mix (i.val + 1) p.1 p.2)) =
      fun p => BlockReplace.height z (pre i p.1) (p.1 i) (post i p.2) := by
    funext p; exact readWord_mix_succ z i p.1 p.2
  have eG : gap (readWord z) i = fun p =>
      BlockReplace.height z (pre i p.1) (p.1 i) (post i p.2) -
        BlockReplace.height z (pre i p.1) (p.2 i) (post i p.2) := by
    funext p; simp only [gap, readWord_mix_succ, readWord_mix]
  refine ⟨?_, ?_, ?_⟩
  · rw [eF]
    have := (hFm.integrable (by norm_num)).add hQi
    simpa using this
  · rw [eG]; exact hGm
  · rw [eG]; exact hGl

omit [IsProbabilityMeasure P] in
/-- The assembly: the fourth norm of the centred readout from the gaps. -/
lemma core (hBR : BlockReplace.{0}) (z : Option (ZMod L)) (hW : MeasurePreserving W P Q)
    (hσ : ∀ i : Fin k, MeasurePreserving (Intervals.swapAt i) (Q.prod Q) (Q.prod Q))
    (hk : 0 < k) (hfit : ∀ ω j, Fits (W ω j))
    (hlen : Integrable (fun ω => ((List.ofFn (W ω)).flatten.length : ℝ)) P)
    (word : Ω → List (Letter L)) (hflat : ∀ᵐ ω ∂P, (List.ofFn (W ω)).flatten = word ω)
    (c : Fin k → ℝ) (M : ℝ)
    (hR : ∀ i : Fin k, MemLp (fun ω => Passages.flatRange (pre i (W ω))) 4 P ∧
      lpNorm (fun ω => Passages.flatRange (pre i (W ω))) 4 P ≤ M)
    (hD : ∀ i : Fin k, MemLp (fun ω => Passages.cost (W ω i) (c i)) 4 P ∧
      lpNorm (fun ω => Passages.cost (W ω i) (c i)) 4 P ≤ M) :
    let X := fun ω => readout z (run (word ω) 0)
    let X₀ := fun ω => X ω - ∫ ξ, X ξ ∂P
    MemLp X₀ 4 P ∧ lpNorm X₀ 4 P ^ 2 ≤ 64 * k * M^2 := by
  intro X X₀
  have hb := fun i => block_gap hBR z hW hfit hlen i (c i) M (hR i) (hD i)
  have hF : Integrable (readWord z) Q := by
    have h0 := (hb ⟨0, hk⟩).1
    exact ((mix_preserving Q hσ 1).integrable_comp
      (measurable_of_countable _).aestronglyMeasurable).1 h0
  have hdoob := doob Q hσ hF (4 * M) fun i hi => (hb ⟨i, hi⟩).2
  have hXW : X =ᵐ[P] readWord z ∘ W := by
    filter_upwards [hflat] with ω hω
    simp [X, readWord, hω]
  have hmean : ∫ ξ, X ξ ∂P = ∫ x, readWord z x ∂Q := by
    rw [integral_congr_ae hXW, ← hW.map_eq,
      integral_map hW.measurable.aemeasurable (measurable_of_countable _).aestronglyMeasurable]
    rfl
  have hX₀ : X₀ =ᵐ[P] (fun w => readWord z w - ∫ x, readWord z x ∂Q) ∘ W := by
    filter_upwards [hXW] with ω hω
    simp only [X₀, hmean, Function.comp, hω]
  have hc := lp_comp hW (measurable_of_countable
    (fun w => readWord z w - ∫ x, readWord z x ∂Q)).aestronglyMeasurable 4
  refine ⟨(hc.1.2 hdoob.1).ae_eq hX₀.symm, ?_⟩
  rw [lpNorm_congr hX₀, hc.2]
  calc _ ≤ 4 * k * (4 * M)^2 := hdoob.2
    _ = 64 * k * M^2 := by ring

end LateUpper

end TetrominoDeposition.Ring
