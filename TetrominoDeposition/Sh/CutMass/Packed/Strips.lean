/- Le Chen. A4. Split the square clocks at the physical beginning of the last strip. -/
module

public import TetrominoDeposition.Sh.CutMass.Packed.Local
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Filter
open scoped Classical

namespace TetrominoDeposition.Sh.Cuts.Parts.Supply.Packed

open Graphical Shells Anchor
open Shells.Variables (Scales)

open Addition (clip)
open Shells.Variables (radius)
open scoped ENNReal NNReal
open ProbabilityTheory

variable {n m : Counts} {T : Time} {d : Data} {z w : Point} {v K D W b h L r ξ : ℝ}
  {S : Scales} {F : Finset Point} {p : ℕ}
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {N : Ω → Counts}

lemma clip_before {a : Time} (hr : 0 ≤ r) (ha : T-z.1.toNNReal ≤ a) :
    clip T z r W (cutCounts a n) = clip T z r W n := by
  have hb : T-(z.1+r).toNNReal ≤ a :=
    (tsub_le_tsub_left (Real.toNNReal_mono (le_add_of_nonneg_right hr)) T).trans ha
  funext i t
  simp only [clip,cutCounts,min_eq_left hb,min_eq_left ((min_le_right _ _).trans ha)]

lemma clip_after (hr : 0 ≤ r) (T : Time) (z : Point) (W : ℝ) :
    ∃ f : Counts → Counts, Measurable f ∧
      ∀ n, clip T z r W n = f (Cell.elapsed (T-(z.1+r).toNNReal) n) := by
  let a := T-(z.1+r).toNNReal
  let b := T-z.1.toNNReal
  have hab : a ≤ b := tsub_le_tsub_left (Real.toNNReal_mono (le_add_of_nonneg_right hr)) T
  refine ⟨fun k i t => if |(i:ℝ)-z.2| ≤ 4*W then k i (min (a+t) b - a) else 0,?_,?_⟩
  · refine Measurable.of_eval fun i => Measurable.of_eval fun t => ?_
    split <;> fun_prop
  · intro n
    funext i t
    change (if |(i:ℝ)-z.2| ≤ 4*W then n i (min (a+t) b) - n i a else 0) =
      if |(i:ℝ)-z.2| ≤ 4*W then n i (a + (min (a+t) b - a)) - n i a else 0
    rw [add_tsub_cancel_of_le (show a ≤ min (a+t) b from le_min le_self_add hab)]

lemma strip_mul {a : Time} {A E : Set Counts} (hn : Clocks P N)
    (hA : MeasurableSet A) (hE : MeasurableSet E) (hr : 0 ≤ r)
    (ha : a = d.T-(z.1+r).toNNReal) :
    P.real {ω | cutCounts a (N ω) ∈ A ∧ clip d.T z r W (N ω) ∈ E} =
      P.real {ω | cutCounts a (N ω) ∈ A} * P.real {ω | clip d.T z r W (N ω) ∈ E} := by
  subst a
  obtain ⟨f,hf,he⟩ := clip_after hr d.T z W
  simp only [he]
  have hi := (cut_same hn (d.T-(z.1+r).toNNReal)).1.measure_inter_preimage_eq_mul
    A (f ⁻¹' E) hA (hE.preimage hf)
  exact (congrArg ENNReal.toReal hi).trans ENNReal.toReal_mul

lemma strip_bound (hn : Clocks P N) (hξ : 0 < ξ) (d : Data) (I : Finset ℕ) (z : ℕ → Point)
    (W : ℕ → ℝ) (E : ℕ → Set Counts)
    (hr : ∀ j ∈ I, 0 ≤ radius j)
    (hE : ∀ j ∈ I, MeasurableSet (E j))
    (hf : ∀ j ∈ I, P.real {ω | clip d.T (z j) (radius j) (W j) (N ω) ∈ E j} ≤ ξ)
    (hd : (I : Set ℕ).Pairwise (fun i j =>
      Disjoint (Icc (z i).1 ((z i).1 + radius i)) (Icc (z j).1 ((z j).1 + radius j)))) :
    P.real {ω | ∀ j ∈ I, clip d.T (z j) (radius j) (W j) (N ω) ∈ E j} ≤ ξ ^ I.card := by
  induction I using Finset.strongInductionOn with
  | _ I ih =>
    rcases I.eq_empty_or_nonempty with rfl|hI
    · simp
    obtain ⟨k,hk,hmin⟩ := I.exists_min_image (fun j => (z j).1) hI
    let J := I.erase k
    have sub : J ⊆ I := Finset.erase_subset _ _
    let a := d.T-((z k).1+radius k).toNNReal
    let A := {n | ∀ j ∈ J, clip d.T (z j) (radius j) (W j) n ∈ E j}
    have hA : MeasurableSet A :=
      test_forall fun j => by
        by_cases hj : j ∈ J
        · exact test_imp (test_const _) ((hE _ (sub hj)).preimage (clip_meas _ _ _ _))
        · simp [hj]
    have he (n : Counts) : cutCounts a n ∈ A ↔ n ∈ A := by
      have he' (j : ℕ) (hj : j ∈ J) : d.T-(z j).1.toNNReal ≤ a := by
        have hh := sub hj
        have hle : (z k).1+radius k ≤ (z j).1 := by
          by_contra! h
          exact Set.disjoint_left.mp (hd hh hk (Finset.mem_erase.mp hj).1)
            (show (z j).1 ∈ Icc _ _ from ⟨le_rfl,le_add_of_nonneg_right (hr _ hh)⟩)
            ⟨hmin j hh,h.le⟩
        exact tsub_le_tsub_left (Real.toNNReal_mono hle) _
      exact forall_congr' fun j => forall_congr' fun hj => by
        rw [clip_before (hr _ (sub hj)) (he' j hj)]
    have hset : {ω | ∀ j ∈ I, clip d.T (z j) (radius j) (W j) (N ω) ∈ E j} =
        {ω | cutCounts a (N ω) ∈ A ∧ clip d.T (z k) (radius k) (W k) (N ω) ∈ E k} := by
      ext ω
      simp only [mem_ofPred_eq,he]
      exact ⟨fun h => ⟨fun j hj => h j (sub hj),h k hk⟩,
        fun h j hj => if heq : j = k then heq.symm ▸ h.2
          else h.1 j (Finset.mem_erase.mpr ⟨heq,hj⟩)⟩
    have hc : I.card = J.card+1 := (Finset.card_erase_add_one hk).symm
    rw [hset,strip_mul hn hA (hE k hk) (hr k hk) rfl,hc,pow_succ]
    refine mul_le_mul ?_ (hf _ hk) measureReal_nonneg (pow_nonneg hξ.le _)
    rw [show {ω | cutCounts a (N ω) ∈ A} = {ω | N ω ∈ A} from Set.ext fun ω => he (N ω)]
    exact ih J (Finset.erase_ssubset hk) (fun _ hj => hr _ (sub hj))
      (fun _ hj => hE _ (sub hj)) (fun _ hj => hf _ (sub hj)) (hd.mono sub)

end TetrominoDeposition.Sh.Cuts.Parts.Supply.Packed
