/-
Le Chen. L:mix-shell, the fields after every exchange. Almost surely, each assigned field is
regular, has infinitely many launches at every site in both halves, and has no launch at a
shell boundary. Port of Shells/Variables {TransferLaw, NoFaces, Common} to sticky radii. Book,
Chapter 19.
-/
module

public import TetrominoDeposition.Mix.Shell.Clocks
public import TetrominoDeposition.Shells.Variables.Common

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set
open scoped NNReal

namespace TetrominoDeposition.Mix.Shell

open Ages (Diagram)
open Graphical (Counts regular)
open Cell (RecordZ AxisZ Copies Bits stored)
open Shells (RegularAxis Launch)
open Shells.Variables (Band side sampled inner outer left right radius Trace Smooth total recolour
  restore total_rate stream_decode side_law sample_law sample_trace smooth_exchange outer_eq
  radius_pos half_regular)

universe v
variable {S : Type v} [MeasurableSpace S] (X : Diagram S)

/-- A stored half that is full, with no launch at the sticky ages 2^k. -/
def Quiet (x : RecordZ) : Prop :=
  Trace x ∧ Plenty (total x, recolour x) ∧
    ∀ k i, ¬ Graphical.ring (total x) i (X.physical (radius k))

variable {X} in
lemma Quiet.full {x : RecordZ} (h : Quiet X x) : Full x := ⟨_, h.2.1, restore h.1⟩

lemma quiet_ae {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f : Ω → RecordZ} (hf : MeasurePreserving f μ (X.law.map (stored X.N X.B)))
    (ht : ∀ᵐ w ∂μ, Trace (f w)) : ∀ᵐ w ∂μ, Quiet X (f w) := by
  have hr := total_rate X.clocks hf ht
  have hq : ∀ᵐ w ∂μ, ∀ k i, ¬ Graphical.ring (total (f w)) i (X.physical (radius k)) :=
    ae_all_iff.mpr fun k => ae_all_iff.mpr fun i => Cell.quiet_at hr i _
  filter_upwards [ht, Graphical.regular_ae hr, Cell.sites_unbounded hr, hq] with w h1 h2 h3 h4
  exact ⟨h1, ⟨h2, h3⟩, h4⟩

lemma quiet_ring {x : RecordZ} (h : Quiet X x) (i : ℤ) (e : Bool) (k : ℕ) :
    ¬ Graphical.ring (fun j t => (x (j,e) t).toNat) i (X.physical (radius k)) := by
  have he : (fun j t => (x (j,e) t).toNat) = Cell.stream e (total x) (recolour x) :=
    funext fun j => funext fun t => (stream_decode h.1 j t e).symm
  rw [he, Cell.stream_ring h.2.1.1]
  exact fun hj => h.2.2 k i hj.1

lemma clear_time {Y : AxisZ} (h : ∀ b, Quiet X (side b Y)) {t : ℝ}
    (ht : t = 0 ∨ ∃ k, |t| = radius k) (z : Cell.Tag) : ¬ Launch Y (t / X.α) z := by
  have e : (|t / X.α|).toNNReal = X.physical |t| := by
    rw [abs_div, abs_of_pos X.pos]
    rfl
  intro hl
  unfold Launch at hl
  dsimp only at hl
  rw [e] at hl
  rcases ht with rfl | ⟨k, hk⟩
  · have := hl.1
    simp [Diagram.physical] at this
  · rw [hk] at hl
    split_ifs at hl
    · exact quiet_ring X (h true) z.1 z.2 k hl
    · exact quiet_ring X (h false) z.1 z.2 k hl

lemma clear_shell {Y : AxisZ} (h : ∀ b, Quiet X (side b Y)) (I : Band) : ageClear X I Y := by
  have hi : inner I = 0 ∨ ∃ k, |inner I| = radius k := by
    rw [abs_of_nonneg (inner_nonneg I)]
    unfold Shells.Variables.inner
    split
    exacts [.inl rfl, .inr ⟨_, rfl⟩]
  have ho : ∃ k, |outer I| = radius k := ⟨I.2, by rw [outer_eq, abs_of_pos (radius_pos _)]⟩
  intro z
  constructor <;> refine clear_time X h ?_ z
  · unfold left
    split
    exacts [hi, .inr (by rwa [abs_neg])]
  · unfold right
    split
    exacts [.inr ho, by rwa [abs_neg, neg_eq_zero]]

/-- After every list of exchanges both halves of both fields are quiet. -/
def Sound (A : ℝ → ℝ) (t₀ D : ℝ) (z : Copies) : Prop :=
  ∀ L i b, Quiet X (side b (side i (ageAssign X A t₀ D L z)))

lemma Sound.axis {A : ℝ → ℝ} {t₀ D : ℝ} {z : Copies} (h : Sound X A t₀ D z) (L : List ℕ)
    (i : Bool) : RegularAxis (side i (ageAssign X A t₀ D L z)) ∧
      ∀ I, ageClear X I (side i (ageAssign X A t₀ D L z)) := by
  refine ⟨?_, clear_shell X (h L i)⟩
  exact ⟨_, _, _, _, (h L i true).2.1.1, (h L i false).2.1.1,
    Prod.ext (restore (h L i true).1) (restore (h L i false).1)⟩

/-- Every half of every assigned field has the law of a stored half. -/
lemma half_law (A : ℝ → ℝ) (t₀ D : ℝ) (L : List ℕ) (i b : Bool) : MeasurePreserving
    (fun w => side b (side i (ageAssign X A t₀ D L (sampled (stored X.N X.B) w))))
    ((X.law.prod X.law).prod (X.law.prod X.law)) (X.law.map (stored X.N X.B)) := by
  have := Cell.stored_prob X.clocks
  exact (side_law _ b).comp ((side_law _ i).comp
    ((Cell.assignment_law X.clocks (L.map (ageCylinder X A t₀ D))).comp (sample_law X.clocks)))

theorem sound_ae (A : ℝ → ℝ) (t₀ D : ℝ) :
    ∀ᵐ w ∂(X.law.prod X.law).prod (X.law.prod X.law),
      Sound X A t₀ D (sampled (stored X.N X.B) w) := by
  unfold Sound
  refine ae_all_iff.mpr fun L => ae_all_iff.mpr fun i => ae_all_iff.mpr fun b => ?_
  refine quiet_ae X (half_law X A t₀ D L i b) ?_
  filter_upwards [sample_trace X.clocks] with w hw
  have sm (R : List ℕ) (z : Copies) (hz : Smooth z) : Smooth (ageAssign X A t₀ D R z) := by
    induction R generalizing z with
    | nil => exact hz
    | cons l R ih => exact ih _ (smooth_exchange hz _)
  exact sm L _ hw i b

end TetrominoDeposition.Mix.Shell
