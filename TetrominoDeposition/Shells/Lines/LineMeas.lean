/-
Le Chen. The tests of the least costs are measurable in the clocks, the lines and the
offsets together. A line enters only by integers: the sites of its tube, its rounded sites and
the ceiling of a target. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Lines.Reach
public import TetrominoDeposition.Shells.Lines.Tubes
public import TetrominoDeposition.Shells.Lines.Grid
public import Mathlib.MeasureTheory.Function.Floor

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace TetrominoDeposition.Shells.Lines

open Cell (AxisZ)
open Variables (Scales)
open GainLinks (Links links_read)

variable {M : Type*} [MeasurableSpace M]

/-- A test with countably many versions, the version read measurably from the sample. -/
theorem countable_test {β : Type*} [Countable β] [MeasurableSpace β] [MeasurableSingletonClass β]
    {q : β → M → Prop} {g : M → β} (hg : Measurable g) (h : ∀ b, MeasurableSet {w | q b w}) :
    MeasurableSet {w | q (g w) w} := by
  have he : {w | q (g w) w} = ⋃ b, g ⁻¹' {b} ∩ {w | q b w} := by
    ext w
    simp only [mem_iUnion,mem_inter_iff,mem_preimage,mem_singleton_iff]
    exact ⟨fun hw => ⟨_,rfl,hw⟩,fun ⟨b,hb,hw⟩ => by subst hb; exact hw⟩
  rw [he]
  exact MeasurableSet.iUnion fun b => (hg (measurableSet_singleton b)).inter (h b)

/-- The tube has the sites of an integer interval. -/
theorem tube_interval (w g d t : ℝ) (z : Datum) (m : ℕ) :
    tube w g d t z m = Icc ⌈w*z.at d (m*t)-g*w⌉ ⌊w*z.at d (m*t)+g*w⌋ := by
  ext i
  change |(i:ℝ)-w*z.at d (m*t)| ≤ g*w ↔ _
  rw [mem_Icc,Int.ceil_le,Int.le_floor,abs_le]
  constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith

theorem at_meas (d s : ℝ) : Measurable fun z : Datum => z.at d s := by
  unfold Datum.at
  fun_prop

theorem round_meas {x : M → ℝ} (h : Measurable x) : Measurable fun w => round (x w) := by
  simp only [round_eq]
  exact Int.measurable_floor.comp (h.add_const _)

theorem slot_meas (S : Scales) (r s d t : ℝ) (m : ℕ) :
    Measurable fun z : Datum => slot S r s d t z m :=
  round_meas (((at_meas d (m*t)).const_mul _).div_const _)

/-- The test of the least cost in a moving tube. -/
theorem reach_meas {X : M → Clock} (hX : Measurable X) {lo hi : ℕ → M → ℤ}
    (hlo : ∀ m, Measurable (lo m)) (hhi : ∀ m, Measurable (hi m)) {x : M → ℤ}
    (hx : Measurable x) (a s v : ℝ) (n : ℕ) {y k : M → ℤ} (hy : Measurable y)
    (hk : Measurable k) :
    MeasurableSet {w | Reach a s v (fun m => Icc (lo m w) (hi m w)) (x w) n (y w) (k w)
      (X w).1} := by
  induction n generalizing y k with
  | zero =>
    exact (measurableSet_eq_fun hy hx).inter (measurableSet_le hk measurable_const)
  | succ n ih =>
    have hl (z i : ℤ) : MeasurableSet {w | Links (a+n*s) s v (v*s-(k w-i:ℤ)) {z} {y w}
        (Icc (lo n w) (hi n w)) (X w).1} := by
      refine countable_test (β := ℤ × ℤ × ℤ × ℤ) (g := fun w => (k w,y w,lo n w,hi n w))
        (q := fun b w => Links (a+n*s) s v (v*s-(b.1-i:ℤ)) {z} {b.2.1}
          (Icc b.2.2.1 b.2.2.2) (X w).1)
        (hk.prodMk (hy.prodMk ((hlo n).prodMk (hhi n)))) fun b => ?_
      obtain ⟨F,hF⟩ := links_read (a+n*s) s v (v*s-(b.1-i:ℤ)) {z} {b.2.1} (Icc b.2.2.1 b.2.2.2)
      have he : {w | Links (a+n*s) s v (v*s-(b.1-i:ℤ)) {z} {b.2.1} (Icc b.2.2.1 b.2.2.2)
          (X w).1} = (fun w => (X w).1) ⁻¹' F := by
        ext w
        exact (hF.2 _ (X w).2).symm
      rw [he]
      exact (measurable_subtypeVal.comp hX) hF.1
    have he : {w | Reach a s v (fun m => Icc (lo m w) (hi m w)) (x w) (n+1) (y w) (k w)
        (X w).1} = ⋃ z : ℤ, ⋃ i : ℤ,
        {w | Reach a s v (fun m => Icc (lo m w) (hi m w)) (x w) n z i (X w).1} ∩
          {w | Links (a+n*s) s v (v*s-(k w-i:ℤ)) {z} {y w} (Icc (lo n w) (hi n w)) (X w).1} := by
      ext w
      simp only [mem_iUnion]
      exact Iff.rfl
    rw [he]
    exact MeasurableSet.iUnion fun z => MeasurableSet.iUnion fun i =>
      (ih measurable_const measurable_const).inter (hl z i)

/-- The same for the tube of a line read from the sample. -/
theorem line_reach_meas {X : M → Clock} (hX : Measurable X) {l : M → Datum}
    (hl : Measurable l) (W g d t : ℝ) {x : M → ℤ} (hx : Measurable x) (a s v : ℝ) (n : ℕ)
    {y k : M → ℤ} (hy : Measurable y) (hk : Measurable k) :
    MeasurableSet {w | Reach a s v (tube W g d t (l w)) (x w) n (y w) (k w) (X w).1} := by
  have he (w : M) : tube W g d t (l w) = fun m : ℕ => Icc ⌈W*(l w).at d (m*t)-g*W⌉
      ⌊W*(l w).at d (m*t)+g*W⌋ := funext fun m => tube_interval W g d t (l w) m
  simp only [he]
  have ha (m : ℕ) : Measurable fun w => W*(l w).at d (m*t) :=
    ((at_meas d (m*t)).comp hl).const_mul W
  exact reach_meas hX (fun m => Int.measurable_ceil.comp ((ha m).sub_const _))
    (fun m => Int.measurable_floor.comp ((ha m).add_const _))
    hx a s v n hy hk

/-- The levels e agree with the tests against the targets T. -/
theorem levels_meas {X : M → Clock} (hX : Measurable X) {l : M → Datum}
    (hl : Measurable l) (W g d t a s v : ℝ) {y : ℕ → M → ℤ} (hy : ∀ j, Measurable (y j))
    {T : ℕ → M → ℝ} (hT : ∀ j, Measurable (T j)) (K : ℕ) {e : ℕ → M → Bool}
    (he : ∀ j, Measurable (e j)) :
    MeasurableSet {w | ∀ j < K, (e j w = true ↔
      Reach a s v (tube W g d t (l w)) (y 0 w) j (y j w) ⌈v*(j*s)-T j w⌉ (X w).1)} := by
  simp only [ofPred_forall]
  refine MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ => ?_
  exact (measurableSet_eq_fun (he j) measurable_const).iff
    (line_reach_meas hX hl W g d t (hy 0) a s v j (hy j) (Int.measurable_ceil.comp ((hT j).const_sub _)))

end TetrominoDeposition.Shells.Lines
