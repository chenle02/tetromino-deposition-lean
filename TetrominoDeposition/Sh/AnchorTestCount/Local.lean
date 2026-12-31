/- Le Chen. Square A4, local readers and the actual refill mesh. -/
module

public import TetrominoDeposition.Sh.AnchorTestCount.Geometry
public import TetrominoDeposition.Sh.AnchorTestCount.Model
public import TetrominoDeposition.Shells.Variables.ScaleRatios
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Function TopologicalSpace
open scoped Classical ENNReal NNReal

namespace TetrominoDeposition.Sh.AnchorTestCount

open Graphical Shells Anchor Exchange Cuts Cuts.Parts Cuts.Parts.Supply
open Cuts.Parts.Supply.Packed
open Shells.Variables (Scales)
universe u
variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {m n : Counts} {J : Set ℤ} {a b : Time} {Q : Refill.Box}

variable {d : Data} {z : Point} {r v K D : ℝ} {S : Scales}

open Addition (clip)

variable {G : Point → Set Counts} {I : Finset Cut} {g : ℝ → ℝ}

def test (S : Scales) (d : Data) (r : ℝ) (G : Point → Set Counts) (z : Cut) : Set Counts :=
  if Active d r z then (clip d.T (translate r z) (6*r) (S.W (6*r))) ⁻¹' G (translate r z)
  else univ

lemma test_meas (hg : ∀ w, MeasurableSet (G w)) (z : Cut) :
    MeasurableSet (test S d r G z) := by
  unfold test
  split
  · exact (hg _).preimage (clip_meas _ _ _ _)
  · exact MeasurableSet.univ

lemma test_local (hr : 0 < r) (z : Cut) : Local (rect d S r z) (test S d r G z) := by
  intro m n hm hn he
  by_cases hz : Active d r z
  swap
  · simp [test,hz]
  let w := translate r z
  obtain ⟨ha,hb⟩ := translated hz
  have hh : clip d.T w (6*r) (S.W (6*r)) m = clip d.T w (6*r) (S.W (6*r)) n := by
    funext i t
    unfold clip
    split
    swap
    · rfl
    rename_i hi'
    have he' (u) (hu : u ∈ Ioc (d.T - (w.1+6*r).toNNReal)
        (min (d.T - (w.1+6*r).toNNReal + t) (d.T - w.1.toNNReal))) :
        ring m i u ↔ ring n i u := by
      have hl : (↑(d.T - (w.1+6*r).toNNReal : Time) : ℝ) < u := hu.1
      have hf : (u:ℝ) ≤ (↑(d.T - w.1.toNNReal : Time) : ℝ) := (le_min_iff.mp hu.2).2
      change 0 ≤ w.1-8*(6*r) at ha
      change w.1+8*(6*r) ≤ d.T at hb
      rw [NNReal.coe_sub (Real.toNNReal_le_iff_le_coe.mpr (by linarith)),
        Real.coe_toNNReal _ (by linarith)] at hl hf
      refine he i u ⟨?_,hi'⟩
      dsimp [w,translate] at hl hf
      constructor <;> linarith
    exact le_antisymm (increment_le hm.1 hn.1 fun u hu => (he' u hu).mp)
      (increment_le hn.1 hm.1 fun u hu => (he' u hu).mpr)
  simp only [test,ite_eq_left hz,mem_preimage]
  exact iff_of_eq (congrArg (fun x => x ∈ G w) hh)

def event (S : Scales) (d : Data) (v K r : ℝ) (G : Point → Set Counts) (z : Cut) :=
  test S d r G z ∩ postPass S d v K (6*r) (translate r z)

lemma readers (hr : 0 < r) (hg : ∀ w, MeasurableSet (G w)) (z : Cut) :
    MeasurableSet (test S d r G z) ∧ Local (rect d S r z) (test S d r G z) ∧
    MeasurableSet (event S d v K r G z) ∧
      (Active d r z → ∀ n, good n → (n ∈ event S d v K r G z ↔ n ∈ test S d r G z ∧
        (box d S D r z).Encounter S n v K)) := by
  refine ⟨test_meas hg z,test_local hr z,(test_meas hg z).inter
    (postPass_meas _ _ _ _ _ _),fun hz n hn => ?_⟩
  rw [event,mem_inter_iff,postPass_iff hn (by positivity) (translated hz),encounter_iff hr hz]

lemma translate_inj (r : ℝ) : Injective (translate r) := by
  intro z y h
  have hx : z.1 - 3*r = y.1 - 3*r := congrArg Prod.fst h
  have hy := congrArg Prod.snd h
  exact Prod.ext (by linarith) hy

lemma mesh (hs : S.Physical g) (hr : 0 < r) (h₀ : S.t₀ ≤ r) (hp : Packed d S r I) :
    (∀ w ∈ I.image (translate r), Inside d (6*r) w) ∧
      Loose S (6*r) (I.image (translate r)) := by
  constructor
  · intro w hw
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hw
    exact translated (hp.1 z hz)
  have hw := hs.upperWidth h₀ (show r ≤ 6*r by linarith)
  rw [mul_div_cancel_right₀ _ hr.ne'] at hw
  intro x hx y hy hxy
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hy
  rcases hp.2 a ha b hb (fun h => hxy (congrArg _ h)) with h|h
  · left
    dsimp [translate]
    rw [sub_sub_sub_cancel_right]
    linarith
  · right
    dsimp [translate]
    linarith

lemma exterior (hr : 0 < r) (hw : 0 < S.W (6*r)) {f : Counts → ℝ≥0∞}
    (hf : Measurable f) (he : ∀ m n, good m → good n →
      (∀ i t, ¬(∃ z ∈ I, rect d S r z i t) → (ring m i t ↔ ring n i t)) → f m = f n) :
    Exterior d S (6*r) (I.image (translate r)) f := by
  refine ⟨hf,?_⟩
  intro w hw' b hb m n hm hn h
  obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hw'
  refine he m n hm hn fun i t ht => ⟨h.1 _ _,fun h' => ?_⟩
  by_contra hc
  obtain ⟨⟨hl,hu⟩,hi'⟩ := h.2 i t h' hc
  dsimp [translate] at hl hu hi'
  exact ht ⟨z,hz,⟨hl,by linarith⟩,by linarith⟩

end TetrominoDeposition.Sh.AnchorTestCount
