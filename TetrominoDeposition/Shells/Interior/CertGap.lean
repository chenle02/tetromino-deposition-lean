/-
Le Chen. A finite list of launch times has a common mesh resolution. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Interior.CertMask
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Function Filter
open scoped ENNReal NNReal

namespace TetrominoDeposition.Shells.Interior

open Cell (AxisZ Tag)

def CertGap (S : Set ℝ) (ε : ℝ) : Prop :=
  ∀ t ∈ S, ∀ s ∈ S, t < s → t + 2*ε < s

variable {S U : Set ℝ} {ε a b t s : ℝ} {n : ℕ}

lemma certGap_fine (hf : S.Finite) (a b : ℝ) :
    ∀ᶠ n : ℕ in atTop, CertGap S ((b-a)/n) := by
  unfold CertGap
  refine hf.eventually_all.mpr fun t _ => hf.eventually_all.mpr fun s _ => ?_
  by_cases h : t < s
  · filter_upwards [(tendsto_const_div_atTop_nhds_zero_nat (b-a)).eventually
      (gt_mem_nhds (show 0 < (s-t)/2 by linarith))] with n hn
    intro _
    change (b-a)/n < (s-t)/2 at hn
    linarith
  · exact Eventually.of_forall fun _ h' => (h h').elim

lemma CertGap.mono (h : CertGap S ε) (hu : U ⊆ S) : CertGap U ε :=
  fun t ht s hs => h t (hu ht) s (hu hs)

lemma CertGap.strict (h : CertGap S ε) {f : ℝ → ℝ}
    (hf : ∀ t ∈ S, |f t - t| ≤ ε) : StrictMonoOn f S := by
  intro t ht s hs hts
  linarith [(abs_le.mp (hf t ht)).2,(abs_le.mp (hf s hs)).1,h t ht s hs hts]

lemma CertGap.same (h : CertGap S ((b-a)/n)) (hab : a < b) (i : Fin n)
    (ht : t ∈ S) (hs : s ∈ S)
    (ht' : t ∈ Ioo (gridEdge a b n i) (gridEdge a b n (i.val+1)))
    (hs' : s ∈ Ioo (gridEdge a b n i) (gridEdge a b n (i.val+1))) : t = s := by
  obtain ⟨_,h₁,h₂⟩ := grid_near hab i ht'
  rcases lt_trichotomy t s with hts|hts|hts
  · linarith [h t ht s hs hts,hs'.2,hs'.1]
  · exact hts
  · linarith [h s hs t ht hts,hs'.1,hs'.2]

end TetrominoDeposition.Shells.Interior
