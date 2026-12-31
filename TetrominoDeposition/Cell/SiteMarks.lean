/-
Le Chen. The marks of a field read site by site, from its two counts at a countable dense set
of times. No condition relates two sites. Used for the tests of one slab, Book, Chapter 15.
-/
module

public import TetrominoDeposition.Cell.IncrementTest
public import TetrominoDeposition.Cell.ColourJumps

@[expose] public section
noncomputable section

open Function Set Filter MeasureTheory TopologicalSpace
open scoped Topology

namespace TetrominoDeposition.Cell

open Graphical Competition

lemma left_near {f : Time → ℕ} (hm : Monotone f) {u : Time} (hu : 0 < u) :
    ∃ q < u, ∀ v, q ≤ v → v < u → f v = leftLim f u := by
  have h := hm.tendsto_leftLim u
  rw [nhds_discrete, tendsto_pure] at h
  obtain ⟨l,hl,hs⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' hu).1 h
  obtain ⟨q,h₁,h₂⟩ := exists_between (show l < u from hl)
  exact ⟨q,h₂,fun v hv hvu => hs ⟨h₁.trans_le hv,hvu⟩⟩

lemma right_near {f : Time → ℕ} (hc : IsCadlag f) (u : Time) :
    ∃ r > u, ∀ v, u ≤ v → v < r → f v = f u := by
  have h : Tendsto f (𝓝[>] u) (𝓝 (f u)) := hc.isRightContinuous u
  rw [nhds_discrete, tendsto_pure] at h
  obtain ⟨r,hr,hs⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 h
  refine ⟨r,hr,fun v hv hvr => ?_⟩
  rcases hv.eq_or_lt with e | e
  · rw [e]
  · exact hs ⟨e,hvr⟩

/-- Each of the two counts of a site is a path. -/
def SitePaths (x : ClockField) : Prop :=
  ∀ p, x p 0 = 0 ∧ Monotone (x p) ∧ IsCadlag (x p)

lemma counts_mono {x : ClockField} (hx : SitePaths x) (i : ℤ) : Monotone (countsOf x i) :=
  fun _ _ h => add_le_add ((hx (i,true)).2.1 h) ((hx (i,false)).2.1 h)

lemma counts_left {x : ClockField} (hx : SitePaths x) (i : ℤ) {u : Time} (hu : 0 < u) :
    leftLim (countsOf x i) u = leftLim (x (i,true)) u + leftLim (x (i,false)) u := by
  obtain ⟨q₁,h₁,g₁⟩ := left_near (hx (i,true)).2.1 hu
  obtain ⟨q₂,h₂,g₂⟩ := left_near (hx (i,false)).2.1 hu
  obtain ⟨q₃,h₃,g₃⟩ := left_near (counts_mono hx i) hu
  let q := max q₁ (max q₂ q₃)
  have hq : q < u := max_lt h₁ (max_lt h₂ h₃)
  rw [← g₁ q (le_max_left _ _) hq, ← g₂ q ((le_max_left _ _).trans (le_max_right _ _)) hq,
    ← g₃ q ((le_max_right _ _).trans (le_max_right _ _)) hq]
  rfl

open scoped Classical in
/-- The mark of a key: the first count is the one that grows with this launch. -/
def markOf (x : ClockField) : Bits := fun z =>
  decide (∃ a b : ℕ, countsOf x z.1 (denseSeq Time a) = z.2 ∧
    countsOf x z.1 (denseSeq Time b) = z.2 + 1 ∧
    x (z.1,true) (denseSeq Time b) = x (z.1,true) (denseSeq Time a) + 1)

lemma markOf_meas : Measurable markOf := by
  refine Measurable.of_eval fun z => measurable_to_bool ?_
  have : (fun x => markOf x z) ⁻¹' {true} =
      ⋃ a : ℕ, ⋃ b : ℕ, {x | countsOf x z.1 (denseSeq Time a) = z.2} ∩
        ({x | countsOf x z.1 (denseSeq Time b) = z.2 + 1} ∩
          {x : ClockField | x (z.1,true) (denseSeq Time b) =
            x (z.1,true) (denseSeq Time a) + 1}) := by
    ext x; simp [markOf]
  rw [this]
  have m : ∀ t, Measurable fun x : ClockField => x (z.1,true) t := fun t =>
    (measurable_pi_apply t).comp (measurable_pi_apply (z.1,true))
  exact MeasurableSet.iUnion fun a => MeasurableSet.iUnion fun b =>
    (measurableSet_eq_fun (countsOf_eval_meas _ _) measurable_const).inter
      ((measurableSet_eq_fun (countsOf_eval_meas _ _) measurable_const).inter
        (measurableSet_eq_fun (m _) ((m _).add_const 1)))

open scoped Classical in
theorem mark_read {x : ClockField} (hx : SitePaths x) {i : ℤ} {u : Time} (hu : 0 < u)
    (hj : countsOf x i u = leftLim (countsOf x i) u + 1) :
    markOf x (i,leftLim (countsOf x i) u) = true ↔ leftLim (x (i,true)) u < x (i,true) u := by
  have hl := counts_left hx i hu
  have hs : ∀ v, countsOf x i v = x (i,true) v + x (i,false) v := fun _ => rfl
  have low : ∀ {p v}, v < u → x p v ≤ leftLim (x p) u := fun h => (hx _).2.1.le_leftLim h
  rw [markOf, decide_eq_true_eq]
  dsimp only
  constructor
  · rintro ⟨a,b,h₁,h₂,h₃⟩
    generalize denseSeq Time a = q at h₁ h₃
    generalize denseSeq Time b = r at h₂ h₃
    have hq : q < u := by
      by_contra g
      have := counts_mono hx i (not_lt.1 g)
      omega
    have hr : u ≤ r := by
      by_contra g
      have := (counts_mono hx i).le_leftLim (not_le.1 g)
      omega
    have e₁ := low (p := (i,true)) hq
    have e₂ := low (p := (i,false)) hq
    have e₃ := (hx (i,true)).2.1 hr
    have e₄ := (hx (i,false)).2.1 hr
    have := hs q; have := hs r; have := hs u
    omega
  · intro h
    obtain ⟨q₁,h₁,g₁⟩ := left_near (hx (i,true)).2.1 hu
    obtain ⟨q₂,h₂,g₂⟩ := left_near (hx (i,false)).2.1 hu
    obtain ⟨r₁,k₁,f₁⟩ := right_near (hx (i,true)).2.2 u
    obtain ⟨r₂,k₂,f₂⟩ := right_near (hx (i,false)).2.2 u
    obtain ⟨_,⟨a,rfl⟩,a₁,a₂⟩ := (denseRange_denseSeq Time).exists_between (max_lt h₁ h₂)
    obtain ⟨_,⟨b,rfl⟩,b₁,b₂⟩ := (denseRange_denseSeq Time).exists_between (lt_min k₁ k₂)
    have e₁ := g₁ _ ((le_max_left _ _).trans a₁.le) a₂
    have e₂ := g₂ _ ((le_max_right _ _).trans a₁.le) a₂
    have e₃ := f₁ _ b₁.le (b₂.trans_le (min_le_left _ _))
    have e₄ := f₂ _ b₁.le (b₂.trans_le (min_le_right _ _))
    have mono := (hx (i,false)).2.1.leftLim_le (le_refl u)
    have := hs u
    refine ⟨a,b,?_,?_,?_⟩
    · rw [hs]; omega
    · rw [hs]; omega
    · omega

lemma field_sites {n : Counts} (hn : regular n) (b : Bits) : SitePaths (fieldOf n b) :=
  fun p => let h := ((decomposition n hn b).2 p.2).1 p.1; ⟨h.1,h.2.1,h.2.2.1⟩

lemma markOf_field {n : Counts} (hn : regular n) (b : Bits) {i : ℤ} {k : ℕ} {t : Time}
    (hk : k < n i t) : markOf (fieldOf n b) (i,k) = b (i,k) := by
  obtain ⟨hr,hl⟩ := arrival_spec hn hk
  have h := mark_read (field_sites hn b) (i := i) hr.1
    (by rw [countsOf_field hn]; exact ((hn i).2.2.2.2 _ hr).1)
  rw [countsOf_field hn, hl] at h
  have g : leftLim (fieldOf n b (i,true)) (arrival n i t k) < fieldOf n b (i,true) (arrival n i t k)
      ↔ b (i,k) = true := by
    have := stream_ring (i := i) (t := arrival n i t k) hn b true
    rw [hl] at this
    exact ⟨fun q => (this.1 ⟨hr.1,q⟩).2,fun q => (this.2 ⟨hr,q⟩).2⟩
  exact Bool.eq_iff_iff.2 (h.trans g)

end TetrominoDeposition.Cell
