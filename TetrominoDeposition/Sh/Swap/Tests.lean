/- Le Chen. J1–J3. Four strips, the exterior test and measurability of an attempt. -/
module

public import TetrominoDeposition.Sh.Swap.Exterior
public import TetrominoDeposition.Ordered.Guard
public import TetrominoDeposition.Exchange.Radii.Patch

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory Set Filter Function
open scoped Classical ENNReal NNReal

namespace TetrominoDeposition.Sh.Swap

open Graphical Shells Anchor Exchange
open Shells.Variables (Scales radius side)

namespace Trial

variable {t : Trial} {R : Type} [MeasurableSpace R] {κ : Measure R}
  {c : Changes R} {C p : ℝ} {j i b : ℕ} {x y : Pairs} {G : Set Pairs}

def covers (t : Trial) (j : ℕ) : Prop :=
  1 ≤ j ∧ ∃ e, t.B.h * radius j = radius e

def higher (t : Trial) (b j : ℕ) := {i | i ∈ t.indices ∧ j+b ≤ i}

def strips (t : Trial) (b j : ℕ) :=
  Radii.strips t.B.U t.B.σ t.B.Z t.B.D j (t.higher b j)

lemma guard_eq (t : Trial) (b j : ℕ) : t.guard b j = t.viewAt ⁻¹' t.strips b j := by
  ext x
  exact ⟨fun h i hi I hI => h i hi.1 hi.2 I.1 I.2 hI,
    fun h i hi hb e k hk => h i ⟨hi,hb⟩ (e,k) hk⟩

def passes (t : Trial) (c : Changes R) (b j : ℕ) : Set (Pairs × R) :=
  {z | let y := t.change c j z.1 z.2
       y ∈ Ordered.safe t.M.fresh (t.patch j) ∧ y ∈ t.guard b j ∧ t.diagonal j z.1 y}

lemma shells_meas (hM : t.M.Law) (hg : t.B.Geometry) (hU : t.B.ShellInput t.M) (j : ℕ) :
    MeasurableSet (t.shells j) :=
  (hU.1.split _ hg.1 _ _ 1 j).2.2.2.1.preimage (Ops.view_meas hM.2.2.2.1 _)

lemma guard_meas (hM : t.M.Law) (hg : t.B.Geometry) (hU : t.B.ShellInput t.M) (b j : ℕ) :
    MeasurableSet (t.guard b j) := by
  rw [guard_eq]
  exact (Radii.strips_meas hU.1 hg.1).preimage (Ops.view_meas hM.2.2.2.1 _)

lemma passes_meas {P : Measure Pairs} (hM : t.M.Law) (hg : t.B.Geometry)
    (hU : t.B.ShellInput t.M) (hf : Ordered.FixedLaws P t.M.fresh t.weights (t.patch j))
    (hc : ChangesAt t.B t.M t.n κ c C) (hj : j ∈ t.indices) (b : ℕ) :
    MeasurableSet (t.passes c b j) := by
  have hm := hM.1
  have hν : IsProbabilityMeasure t.M.fresh := by unfold Space.fresh; infer_instance
  obtain ⟨_,H⟩ := (hc j hj).1
  have h := change_meas hM H.meas
  exact ((Ordered.safe_meas hf).preimage h).inter
    (((guard_meas hM hg hU b j).preimage h).inter (test_forall fun k =>
      arrays_meas (originalRecord hM measurable_fst k) (originalRecord hM h k) _))

lemma attempt_meas [IsProbabilityMeasure κ] {P : Measure Pairs}
    (hM : t.M.Law) (hg : t.B.Geometry) (hU : t.B.ShellInput t.M)
    (hf : Ordered.FixedLaws P t.M.fresh t.weights (t.patch j))
    (hc : ChangesAt t.B t.M t.n κ c C) (hj : j ∈ t.indices) (b : ℕ) (p : ℝ) :
    MeasurableSet (t.attempt κ c p b j) :=
  ((shells_meas hM hg hU j).inter (guard_meas hM hg hU b j)).inter
    (measurableSet_le measurable_const (Ordered.measurable_chance (ρ := κ)
      (passes_meas hM hg hU hf hc hj b)))

lemma safe_reads (hf : ∀ v, (t.patch j).fill x v = (t.patch j).fill y v) :
    x ∈ Ordered.safe t.M.fresh (t.patch j) ↔ y ∈ Ordered.safe t.M.fresh (t.patch j) := by
  simp only [Ordered.safe,mem_ofPred_eq,hf]

lemma shell_reads (hg : t.B.Geometry) (hU : t.B.ShellInput t.M)
    (op : Operations t.M.C t.T G (t.M.swap t.T) (t.M.fill t.T)) (hj : t.covers j)
    (hf : ∀ v, (t.patch j).fill x v = (t.patch j).fill y v)
    (hi : x ∈ t.inner j ↔ y ∈ t.inner j) : x ∈ t.shells j ↔ y ∈ t.shells j := by
  obtain ⟨_,e,he⟩ := hj
  unfold shells
  rw [(hU.1.split _ hg.1 _ _ t.B.h j).2.2.2.2]
  exact and_congr hi (Radii.outside_reads (S := t.B.S) op rfl he x y hf)

lemma guard_reads (hg : t.B.Geometry)
    (op : Operations t.M.C t.T G (t.M.swap t.T) (t.M.fill t.T)) (hj : t.covers j)
    (hf : ∀ v, (t.patch j).fill x v = (t.patch j).fill y v) (b : ℕ) :
    x ∈ t.guard b j ↔ y ∈ t.guard b j := by
  rw [guard_eq]
  exact Radii.guard_reads (S := t.B.S) t.M.translates op hj.1 rfl
    (show t.B.h < 1/2 by linarith [hg.2.2.1.2]) x y hf

end Trial

end TetrominoDeposition.Sh.Swap
