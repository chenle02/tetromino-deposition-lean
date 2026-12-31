/-
Le Chen. A measurable count on raw records for the
replacement integrals, including the individual site tests.
-/
module

public import TetrominoDeposition.Sh.Spatial.CountPaths
public import TetrominoDeposition.Sh.Contacts.ReaderPeak
import Mathlib.MeasureTheory.MeasurableSpace.NCard

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory Set
open scoped Classical ENNReal

namespace TetrominoDeposition.Sh.AnchorMoment

open Graphical Shells
open Anchor (path pay pre post)
open AnchorTest (free band)

variable {n m : Counts} {t r s u v y ℓ : Time} {w h : ℝ} {i z k : ℤ}
  {p : History} {K : ℕ}

open Contacts.Reader

def seen (t r : Time) (h : ℝ) (n : Counts) : Set ℤ :=
  {i | decode (code fun k => ∃ x, reaches n t 0 t x 0 k) + ((-h:ℝ) : WithBot ℝ) ≤
    decode (code (reaches n t (t-r) t i 0)) +
      decode (code fun k => ∃ x, reaches n t 0 (t-r) x i k)}

lemma seen_eq (hp : PathMaxima) (hs : ScoreMaxima) (hn : good n) :
    seen t r h n = sites n t r h := by
  ext j
  simp only [seen,sites,mem_ofPred_eq,read_free_eq hp hs hn le_rfl,
    read_free_eq hp hs hn tsub_le_self,read_best_eq hp hn tsub_le_self le_rfl,
    ← WithBot.coe_add,sub_eq_add_neg]
  rfl

lemma seen_mem (t r : Time) (h : ℝ) (i : ℤ) :
    MeasurableSet {n | i ∈ seen t r h n} := by
  have hr (s : Time) (j : ℤ) : Readable (fun n : Counts =>
      decode (code fun k => ∃ x, reaches n t 0 s x j k)) :=
    read_peak fun k => test_exists fun x =>
      reaches_meas measurable_id measurable_const measurable_const t x j k
  have hb : Readable (fun n : Counts => decode (code (reaches n t (t-r) t i 0))) :=
    read_peak (reaches_meas measurable_id measurable_const measurable_const t i 0)
  exact ((hr t 0).map₂ (hb.map₂ (hr (t-r) i) (· + ·)) (fun a b =>
    a + ((-h:ℝ) : WithBot ℝ) ≤ b)) (fun _ p => p) fun _ => test_const _

lemma seen_size (t r : Time) (h : ℝ) : Measurable (fun n => (seen t r h n).ncard) := by
  have hm : Measurable (fun n : Counts => fun i => i ∈ seen t r h n) :=
    Measurable.of_eval fun i => measurableSet_setOfPred.mp (seen_mem t r h i)
  exact measurable_ncard.comp (MeasurableEquiv.setOfPred.measurable.comp hm)

end TetrominoDeposition.Sh.AnchorMoment
