/-
Le Chen. The extended supremum over a countable set of faces and scripts. Book, Chapter
16.
-/
module

public import TetrominoDeposition.Shells.Free.TailScript

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Shells.Free

open MeasureTheory
open scoped ENNReal

open Cell (AxisZ)
open Variables (Scales)
open Diameter (Script)
open Interior (scriptBand)

namespace Tail

def clipped (S : Scales) (v rate a s : ℝ) (z i j : ℤ) (J : Set ℤ) (X : AxisZ) : ℝ≥0∞ :=
  ⨆ l : cuts a s, ⨆ u : cuts a s, ⨆ k : Script,
    (passes S s z i j J l u k).indicator
      (fun Y => weight S v rate s (scriptBand l u k Y)) X

lemma clipped_meas (S : Scales) (v rate a s : ℝ) (z i j : ℤ) (J : Set ℤ) :
    Measurable (clipped S v rate a s z i j J) := by
  let : Countable (cuts a s) := (cuts_countable a s).to_subtype
  unfold clipped
  exact Measurable.iSup fun l => Measurable.iSup fun u => Measurable.iSup fun k =>
    (script_weight S v rate s l u k).indicator (passes_meas S s z i j J l u k)

variable {S : Scales} {v rate a s : ℝ} {z i j : ℤ} {J K : Set ℤ} {X : AxisZ} {t : ℝ≥0∞}

lemma lt_clipped :
    t < clipped S v rate a s z i j J X ↔
    ∃ l u : cuts a s, ∃ k, X ∈ passes S s z i j J l u k ∧
      t < weight S v rate s (scriptBand l u k X) := by
  simp only [clipped,lt_iSup_iff]
  constructor
  · rintro ⟨l,u,k,hk⟩
    by_cases h : X ∈ passes S s z i j J l u k
    · rw [indicator_of_mem h] at hk
      exact ⟨l,u,k,h,hk⟩
    rw [indicator_of_notMem h] at hk
    exact (not_lt_of_ge bot_le hk).elim
  · rintro ⟨l,u,k,h,hk⟩
    exact ⟨l,u,k,by rw [indicator_of_mem h]; exact hk⟩

lemma lt_clipped_mono (h : J ⊆ K) (ht : t < clipped S v rate a s z i j J X) :
    t < clipped S v rate a s z i j K X := by
  obtain ⟨l,u,k,⟨hlu,hk,hi,hj,hp⟩,hw⟩ := lt_clipped.mp ht
  exact lt_clipped.mpr ⟨l,u,k,⟨hlu,hk,hi,hj,fun r hr => h (hp r hr)⟩,hw⟩

end Tail

end TetrominoDeposition.Shells.Free
