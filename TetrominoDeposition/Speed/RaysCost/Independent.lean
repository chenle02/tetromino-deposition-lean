/-
Le Chen. Independent measurable score fields on successive slabs. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Speed.RaysAssembly.Interfaces
public import TetrominoDeposition.Speed.GradientSubadd
public import TetrominoDeposition.Ages.KernelProof
public import TetrominoDeposition.Ages.PinnedInputRead
public import TetrominoDeposition.Cell.DisjointRegions

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter

namespace TetrominoDeposition.Speed.RaysCost

open Graphical Cell Ages Rays

private lemma piece_fields {Ω : Type*} [MeasurableSpace Ω] (X : Diagram Ω)
    {k : ℕ} (a : Fin k → ℝ) (T : ℝ)
    (hd : ∀ i j, i < j → X.physical (a j) + X.physical T ≤ X.physical (a i)) :
    (∀ i, Measurable (X.piece (a i) T)) ∧
      iIndepFun (fun i => X.piece (a i) T) X.law := by
  let W (i : Fin k) (_ : Tag) := Ioc (X.physical (a i)) (X.physical (a i) + X.physical T)
  have hw : ∀ p, Pairwise fun i j => Disjoint (W i p) (W j p) := by
    intro p i j hij
    apply Set.disjoint_left.mpr
    intro s hi hj
    rcases lt_or_gt_of_ne hij with h|h
    · exact hi.1.not_ge (hj.2.trans (hd i j h))
    · exact hj.1.not_ge (hi.2.trans (hd j i h))
  let g (i : Fin k) (f : Observation → ℕ) (p : Tag) (s : Time) :=
    f (p, X.physical (a i), X.physical (a i) + min s (X.physical T))
  have hg (i : Fin k) : Measurable (g i) :=
    Measurable.of_eval fun _ => Measurable.of_eval fun _ => measurable_pi_apply _
  have he (i : Fin k) : X.piece (a i) T = g i ∘ region (W i) ∘ clocksOf X.N X.B := by
    funext ω p s
    have h : X.physical (a i) ≤ X.physical (a i) + min s (X.physical T) ∧
        Ioc (X.physical (a i)) (X.physical (a i) + min s (X.physical T)) ⊆ W i p :=
      ⟨le_self_add, Ioc_subset_Ioc_right (add_le_add_right (min_le_right _ _) _)⟩
    simp only [Diagram.piece, through, restart, comp_apply, g, region, ite_eq_left h, clocksOf]
  constructor
  · intro i
    rw [he i]
    exact (hg i).comp ((region_meas _).comp (clocks_meas X.clocks))
  · exact ((regions_independent X.clocks hw).comp g hg).congr
      (fun i => Eventually.of_forall fun ω => congrFun (he i).symm ω)

/-- Read the slabs from the terminal end. The representatives agree
simultaneously at every site on a single event of full probability. -/
lemma independent.{v} {Ω : Type v} [MeasurableSpace Ω] (X : Diagram Ω) (u : ℝ)
    {T : ℝ} (ht : 0 < T) (k : ℕ) :
    ∃ F : Fin k → Ω → ℤ → ℝ, (∀ i, Measurable (F i)) ∧ iIndepFun F X.law ∧
      ∀ᵐ ω ∂X.law, ∀ (i : Fin k) (y : ℤ),
        F i ω y = X.score ((k - 1 - i.val : ℕ) * T) T u y ω := by
  let a (i : Fin k) : ℝ := (k - 1 - i.val : ℕ) * T
  have ha (i : Fin k) : 0 ≤ a i := mul_nonneg (Nat.cast_nonneg _) ht.le
  have hd (i j : Fin k) (h : i < j) :
      X.physical (a j) + X.physical T ≤ X.physical (a i) := by
    rw [← X.physical_add (ha j) ht.le]
    apply X.physical_mono
    have hn : (k - 1 - j.val : ℕ) + 1 ≤ k - 1 - i.val := by omega
    have hr : ((k - 1 - j.val : ℕ) : ℝ) + 1 ≤ ((k - 1 - i.val : ℕ) : ℝ) := by
      exact_mod_cast hn
    simpa only [a, add_mul, one_mul] using mul_le_mul_of_nonneg_right hr ht.le
  obtain ⟨hm,hi⟩ := piece_fields X a T hd
  have hk : X.KernelInput := kernelSupply.{v} X.α lineInput.{v} Ω X rfl
  have hs (i : Fin k) : X.Sees (X.piece (a i) T) (a i) T :=
    ⟨id,measurable_id,Eventually.of_forall fun _ => rfl⟩
  choose f hf he using fun i => (hs i).score_reader hk (ha i) ht.le u
  let g (i : Fin k) (Y : ClockField) (y : ℤ) := f i y Y
  have hg (i : Fin k) : Measurable (g i) := Measurable.of_eval fun y => hf i y
  refine ⟨fun i => g i ∘ X.piece (a i) T, fun i => (hg i).comp (hm i), hi.comp g hg, ?_⟩
  exact ae_all_iff.mpr fun i => ae_all_iff.mpr fun y => (he i y).symm

end TetrominoDeposition.Speed.RaysCost
