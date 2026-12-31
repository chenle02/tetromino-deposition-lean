/-
Le Chen. Low paths into a wide window, from low paths into short windows,
by association for events decreasing under insertion. The number of windows depends on the two
width factors only. Book, Chapter 19, proof of L:mix-a9. The set of records and its two
properties follow `Cell/ScaleShortfallReader.lean`, with the width and the bound free.
-/
module

public import TetrominoDeposition.Mix.WeakTranslate
public import TetrominoDeposition.Cell.ScaleShortfallReader
public import TetrominoDeposition.Cell.ScaleShortfallProduct
public import TetrominoDeposition.Cell.ShortfallCover
public import TetrominoDeposition.Cell.PassageValue
public import TetrominoDeposition.Ages.ScoreSupplyClock

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set

namespace TetrominoDeposition.Mix

open Ages Graphical Cell
open Ages (Diagram)
open Ages.Diagram Ages.Diagram.Confined Ages.Insert Cell.ScaleShortfall

/-- In physical units, on a record: each word into the window pays η per site and stays below c. -/
def lowWords (t : Time) (c η R : ℝ) (z : ℤ) : Set ClockField :=
  {F | ∀ x y q : ℤ, |(y:ℝ) - z| ≤ R → q ∈ wordWeights t F x y → (q:ℝ) + η * |(x:ℝ) - y| ≤ c}

lemma lowWords_meas (t : Time) (c η R : ℝ) (z : ℤ) : MeasurableSet (lowWords t c η R z) :=
  test_forall fun x => test_forall fun y => test_forall fun q =>
    test_imp (test_const _) (test_imp (wordWeights_meas t x y q) (test_const _))

lemma lowWords_down {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {α : unitInterval} {N : Ω → Counts} {M : Ω → Bits} (hm : MarkedClocks α P N M) (t : Time)
    (c η R : ℝ) (z : ℤ) :
    MonotoneByInsertion P α (fun ω => fieldOf (N ω) (M ω)) false (lowWords t c η R z) := by
  intro pt _
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r (hr : (0 : ℝ) < r)
  have hu : (0 : Time) < r.toNNReal := Real.toNNReal_pos.mpr hr
  filter_upwards [regular_ae hm.1, ae_all_iff.mpr fun i => quiet_at hm.1 i r.toNNReal] with ω hn hq
  intro h x y q hy hw
  rw [read_field hn] at hw
  obtain ⟨cs, hp⟩ := hw
  obtain ⟨cs', q', hle, hp'⟩ := lift_window (z := pt.1) hn hu hq pt.2 (M ω) hp
  have hw' : q' ∈ wordWeights t (insertAt pt r.toNNReal (fieldOf (N ω) (M ω))) x y := by
    rw [tracked (regular_add (z := pt.1) hn hu hq) (tracks_add hn hu hq pt.2 (M ω) t)]
    exact ⟨cs', hp'⟩
  have hle' : (q : ℝ) ≤ q' := by exact_mod_cast hle
  linarith [h x y q' hy hw']

variable {S : Type*} [MeasurableSpace S] (X : Diagram S)

lemma weakOn_words (s c η R : ℝ) (z : ℤ) : weakOn X 0 s c η R z =ᵐ[X.law]
    {ω | fieldOf (X.N ω) (X.B ω) ∈
      lowWords (X.physical s) ((c + X.drift * s) / X.d) (η / X.d) R z} := by
  have hd := X.d_pos
  filter_upwards [regular_ae X.clocks.1, (kernel (X := X)).1] with ω hn hg
  replace hg := hg.1
  have key (x y k : ℤ) : (k:ℝ) + η / X.d * |(x:ℝ) - y| ≤ (c + X.drift * s) / X.d ↔
      X.d * k - X.drift * s + 0 * ((x:ℝ) - y) + η * |(x:ℝ) - y| ≤ c := by
    rw [le_div_iff₀ hd, add_mul, mul_right_comm, div_mul_cancel₀ _ hd.ne']
    constructor <;> intro h <;> linarith
  constructor
  · intro h x y q hy hw
    rw [read_field hn] at hw
    have hp : passage (X.N ω) (marks (X.B ω)) 0 (X.physical s) x y ≠ ⊥ := fun h0 => by
      rw [passage_bot] at h0
      exact (h0 ▸ hw : q ∈ (∅ : Set ℤ))
    obtain ⟨k, hk, -⟩ := optimal_weight hg bot_le hp
    have hq : (q:ℝ) ≤ k := by
      exact_mod_cast ((passage_coe hg bot_le).1 hk).2 hw
    have := (key x y k).2 (h x y _ hy ⟨k, by rw [Ages.ScoreSupply.window]; exact hk, rfl⟩)
    linarith
  · rintro h x y q hy ⟨k, hk, rfl⟩
    rw [Ages.ScoreSupply.window] at hk
    refine (key x y k).1 (h x y k hy ?_)
    rw [read_field hn]
    exact ((passage_coe hg bot_le).1 hk).1

/-- **Association over a cover.** The exponent depends on the two width factors only. -/
theorem weak_product {s c η l D A ρ : ℝ} (hl : 0 < l) (hD : 1 ≤ D) (hA : 1 ≤ A)
    (hA' : 2 / l ≤ A) (hs : 0 ≤ s) (hρ : 0 < ρ)
    (h : ρ ≤ X.law.real (weakOn X 0 s c η (⌊l * A ^ 2⌋₊) 0)) :
    ρ ^ (Shortfall.indices l D).card ≤ X.law.real (weakOn X 0 s c η (D * A ^ 2) 0) := by
  set n := ⌊l * A ^ 2⌋₊
  obtain ⟨hn, -, hlen⟩ := Shortfall.size hl hA hA'
  let E := fun j : ↥(Shortfall.indices l D) =>
    lowWords (X.physical s) ((c + X.drift * s) / X.d) (η / X.d) n (j.val * n)
  have hE (j) : ρ ≤ X.law.real {ω | fieldOf (X.N ω) (X.B ω) ∈ E j} := by
    have e := (weakOn_law X le_rfl hs c η n (j.val * n)).2
    rw [measureReal_congr (weakOn_words X s c η n (j.val * n))] at e
    exact h.trans_eq e.symm
  have as := (association X.α S X.law X.N X.B X.clocks).2 _ false E
    (fun _ => lowWords_meas _ _ _ _ _) (fun _ => lowWords_down X.clocks _ _ _ _ _)
  rw [measureReal_congr (weakOn_words X s c η (D * A ^ 2) 0)]
  refine le_trans ?_ (as.trans (measureReal_mono ?_))
  · rw [← Fintype.card_coe, ← Finset.card_univ, ← Finset.prod_const]
    exact Finset.prod_le_prod₀ (fun _ _ => hρ.le) fun j _ => hE j
  intro ω hω x y q hy hw
  have hi : y ∈ Ring.exitStarts 0 (D * A ^ 2) := by
    rw [Ring.Escape.exitStarts_iff]
    simpa using hy
  obtain ⟨j, hj⟩ := Shortfall.cover_index hl hD hn hlen hi
  refine hω j x y q ?_ hw
  rw [abs_le]
  exact_mod_cast (show -(n : ℤ) ≤ y - j.val * n ∧ y - j.val * n ≤ n from hj)

end TetrominoDeposition.Mix
