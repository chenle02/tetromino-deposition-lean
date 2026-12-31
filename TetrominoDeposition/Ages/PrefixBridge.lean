/-
Le Chen. An independent steering interval before the selected flat suffix. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.SteerJoin
public import TetrominoDeposition.Ages.PickedPrefix
public import TetrominoDeposition.Ages.SpreadLaw
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open MeasureTheory Set Filter

namespace TetrominoDeposition.Ages.Diagram

universe v

variable {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω}
  {s τ p W B D : ℝ} {x y : ℤ}

lemma prefix_bridge (h : LineInput.{v}) (hk : X.KernelInput)
    (hs : 0 ≤ s) (hτ : 0 ≤ τ) (hp : 0 ≤ p) (hW : 0 ≤ W)
    (hx : ∀ i : ℤ, |(i:ℝ)| ≤ W → 3/4 ≤ X.law.real (X.success 0 τ 0 B (x-y-i) 0))
    (hp' : X.law.real {ω | ∃ i q, X.HasScore 0 p 0 i 0 ω q ∧
      p*X.speed 0-D ≤ q ∧ |(i:ℝ)| ≤ W}ᶜ ≤ 1/4) :
    1/2 ≤ X.law.real (X.success s (τ+p) 0 (B+D) x y) := by
  let R (a : ℝ) (i : ℤ) := {ω | ∃ q, X.HasScore a p 0 i 0 ω q ∧
    p*X.speed 0-D ≤ q ∧ |(i:ℝ)| ≤ W}
  let A (a : ℝ) := {ω | ∃ i, ω ∈ R a i}
  have hr (a : ℝ) (ha : 0 ≤ a) (i : ℤ) : X.Reads (X.future a) (R a i) :=
    (X.future_sees h hk ha le_rfl p).test hk ha hp 0 i 0 _
  have ha (a : ℝ) (ha : 0 ≤ a) : X.Reads (X.future a) (A a) := reads_exists (hr a ha)
  have he : X.law.real (A τ) = X.law.real (A 0) := by
    simpa only [A,R,mem_ofPred_eq,Finset.mem_singleton,exists_eq_left] using
      spread_law hk hτ le_rfl hp 0 {0} (fun i _ q => p*X.speed 0-D ≤ q ∧ |(i:ℝ)| ≤ W)
  have hf : X.law.real (A τ)ᶜ ≤ 1/4 := by
    rw [probReal_compl_eq_one_sub₀ ((ha τ hτ).nullSet (X.clock_cut h τ).2.1),he,
      ← probReal_compl_eq_one_sub₀ ((ha 0 le_rfl).nullSet (X.clock_cut h 0).2.1)]
    exact hp'
  let site (i : ℤ) := if |(i:ℝ)| ≤ W then i else 0
  let L (i : ℤ) := X.failure 0 τ 0 B (x-y) (site i)
  let E := X.failure 0 (τ+p) 0 (B+D) (x-y) 0
  have hl (i : ℤ) : X.Reads (X.past τ) (L i) := by
    simpa only [zero_add] using! (success_reads h hk le_rfl hτ 0 B (x-y) (site i)).compl
  have hb (i : ℤ) : X.law.real (L i) ≤ 1/4 := by
    have hi : |(site i:ℝ)| ≤ W := by
      unfold site
      split
      · assumption
      simpa using hW
    unfold L
    rw [failure_law h hk le_rfl hτ,failure_prob h hk le_rfl hτ]
    linarith only [hx _ hi]
  have hpart : X.law.real (A τ ∩ E) ≤ 1/4 * X.law.real (A τ) := by
    refine picked_prefix h (ha τ hτ) (hr τ hτ) hl (Eventually.of_forall fun _ h => h) ?_ hb
    filter_upwards [hk.1] with ω hω _ hE i hi
    obtain ⟨q,hq,hq',hi⟩ := hi
    unfold L site
    rw [ite_eq_left hi]
    exact fun h₁ => hE (success_join h₁ ⟨q,hq,hq'⟩ hω.1 hτ hp)
  have hsub : E ⊆ (A τ)ᶜ ∪ (A τ ∩ E) := by
    intro ω hω
    exact (em (ω ∈ A τ)).elim (fun ha => .inr ⟨ha,hω⟩) Or.inl
  have hbad := (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans
    (add_le_add hf (hpart.trans (mul_le_of_le_one_right (by norm_num) measureReal_le_one))))
  have hj := failure_law h hk hs (add_nonneg hτ hp) 0 (B+D) x y
  rw [failure_prob h hk hs (add_nonneg hτ hp)] at hj
  linarith only [hj.le.trans hbad]

end TetrominoDeposition.Ages.Diagram
