/-
Le Chen. T:sh-order. Measurable versions of the samples of two successive slabs.
Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.TwoSlabsTarget
public import TetrominoDeposition.Sh.SlabLocalClosure

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace TetrominoDeposition.Sh.Twin

open Graphical Cell Endgame
open Ages (repin)

variable {S E F : Type*} [MeasurableSpace S] [MeasurableSpace E] [MeasurableSpace F]
  {g : S → Counts} {ρ v : ℝ}

/-- f agrees with a measurable function wherever the counts g are good. -/
def Fit (g : S → Counts) (f : S → E) : Prop :=
  ∃ R : S → E, Measurable R ∧ ∀ s, good (g s) → R s = f s

lemma Fit.of_meas {f : S → E} (h : Measurable f) : Fit g f := ⟨f, h, fun _ _ => rfl⟩

lemma Fit.comp {f : S → E} {k : E → F} (hk : Measurable k) (h : Fit g f) :
    Fit g fun s => k (f s) := by
  obtain ⟨R, hR, e⟩ := h
  exact ⟨fun s => k (R s), hk.comp hR, fun s hs => congrArg k (e s hs)⟩

lemma Fit.prodMk {f : S → E} {k : S → F} (h : Fit g f) (h' : Fit g k) :
    Fit g fun s => (f s, k s) := by
  obtain ⟨R, hR, e⟩ := h
  obtain ⟨R', hR', e'⟩ := h'
  exact ⟨fun s => (R s, R' s), hR.prodMk hR', fun s hs => Prod.ext (e s hs) (e' s hs)⟩

lemma Fit.pi {ι : Type*} {f : S → ι → E} (h : ∀ i, Fit g fun s => f s i) : Fit g f := by
  choose R hR e using h
  exact ⟨fun s i => R i s, Measurable.of_eval hR, fun s hs => funext fun i => e i s hs⟩

lemma Fit.sub {f k : S → ℝ} (h : Fit g f) (h' : Fit g k) : Fit g fun s => f s - k s :=
  (h.prodMk h').comp (measurable_fst.sub measurable_snd)

/-- The fit along a map that returns good counts from good counts. -/
lemma Fit.pull {T : Type*} [MeasurableSpace T] {g' : T → Counts} {p : T → S} {f : S → E}
    (hp : Measurable p) (hg : ∀ t, good (g' t) → good (g (p t))) (h : Fit g f) :
    Fit g' fun t => f (p t) := by
  obtain ⟨R, hR, e⟩ := h
  exact ⟨fun t => R (p t), hR.comp hp, fun t ht => e _ (hg t ht)⟩

lemma laterCounts_meas (a : Time) : Measurable (laterCounts a) := elapsed_meas a

/-- The row over a later slab is the row from time zero of the later counts. -/
lemma row_later (hρ : ρ ∈ Icc (0 : ℝ) 1) {n : Counts} (hn : good n) (a t : Time) (y : ℤ) :
    rowAt ρ v id a (a + t) y n = rowAt ρ v id 0 t y (laterCounts a n) := by
  funext i
  have h := (slabPaths.2.2.2.2.2.2.1 ρ hρ n hn full a).2.1 0 t i y bot_le
  rw [add_zero] at h
  have e : best ρ n full a (a + t) i y = best ρ (laterCounts a n) full 0 t i y := h
  simp only [rowAt, id, e, NNReal.coe_add, add_sub_cancel_left, NNReal.coe_zero, sub_zero]

lemma row_fit (hρ : ρ ∈ Icc (0 : ℝ) 1) (t : Time) (y : ℤ) :
    Fit id (rowAt ρ v id 0 t y) := by
  obtain ⟨R, hR, e⟩ := slabPaths.2.2.2.2.2.1 ρ hρ v t y
  refine ⟨fun n => R (n, full), hR.comp (measurable_id.prodMk measurable_const), fun n hn => ?_⟩
  funext i
  obtain ⟨h0, h1⟩ := e n full hn i
  change _ = match best ρ n full 0 t i y with
    | ⊥ => (false, 0)
    | (q : ℝ) => (true, q - ((t : ℝ) - (0 : Time)) * v)
  split
  · next h => exact h0 h
  · next q h => rw [NNReal.coe_zero, sub_zero]; exact h1 q h

lemma later_row_fit (hρ : ρ ∈ Icc (0 : ℝ) 1) (a t : Time) (y : ℤ) :
    Fit id (rowAt ρ v id a (a + t) y) := by
  obtain ⟨R, hR, e⟩ := row_fit (v := v) hρ t y
  refine ⟨fun n => R (laterCounts a n), hR.comp (laterCounts_meas a), fun n hn => ?_⟩
  refine Eq.trans ?_ (row_later hρ hn a t y).symm
  exact e _ (slabPaths.2.2.2.2.2.2.1 ρ hρ n hn full a).1

abbrev Pair := Profile ℝ × Counts

lemma run_fit (hρ : ρ ∈ Icc (0 : ℝ) 1) (s : Time) (y : ℤ) :
    Fit Prod.snd fun w : Pair => run ρ w.2 full 0 w.1 s y := by
  obtain ⟨⟨R, hR, e⟩, -⟩ := slabPaths.2.2.2.2.1 ρ hρ s y
  exact ⟨fun w => R ((w.2, full), w.1),
    hR.comp ((measurable_snd.prodMk measurable_const).prodMk measurable_fst),
    fun w hw => e _ _ _ hw⟩

lemma gain_fit (hρ : ρ ∈ Icc (0 : ℝ) 1) (s : Time) (y : ℤ) :
    Fit Prod.snd (gainAt ρ v (id : Counts → Counts) s y) :=
  ((run_fit hρ s y).comp (measurable_id.sub_const _)).sub
    (.of_meas ((measurable_pi_apply y).comp measurable_fst))

lemma loss_fit (hρ : ρ ∈ Icc (0 : ℝ) 1) (k : Cut) (s : Time) (y : ℤ) {r : ℝ} (hr : 0 ≤ r) :
    Fit Prod.snd (lossAt ρ (id : Counts → Counts) k s y r) := by
  obtain ⟨-, h⟩ := slabPaths.2.2.2.2.1 ρ hρ s y
  obtain ⟨⟨R, hR, e⟩, -⟩ := h k r hr
  exact (run_fit hρ s y).sub ⟨fun w => R ((w.2, full), w.1),
    hR.comp ((measurable_snd.prodMk measurable_const).prodMk measurable_fst),
    fun w hw => e _ _ _ hw⟩

lemma pinned_fit (hρ : ρ ∈ Icc (0 : ℝ) 1) (s : Time) :
    Fit Prod.snd fun w : Pair => repin (run ρ w.2 full 0 w.1 s) :=
  .pi fun i => (run_fit hρ s i).sub (run_fit hρ s 0)

lemma middle_fit (hρ : ρ ∈ Icc (0 : ℝ) 1) (n : ℕ) :
    Fit Prod.snd (slabMiddle ρ v (id : Counts → Counts) n) := by
  have row : Fit (Prod.snd : Pair → Counts) fun w => rowAt ρ v id n (2 * (n : Time)) 0 w.2 := by
    rw [two_mul]
    exact (later_row_fit hρ n n 0).pull measurable_snd fun _ h => h
  exact row.prodMk ((Fit.of_meas measurable_fst).prodMk
    ((Fit.pi fun y => gain_fit hρ n y).prodMk (gain_fit hρ _ 0)))

lemma fresh_fit (hρ : ρ ∈ Icc (0 : ℝ) 1) (n : ℕ) :
    Fit Prod.snd (slabFresh ρ v (id : Counts → Counts) n) :=
  ((row_fit hρ n 0).pull (g' := (Prod.snd : Pair → Counts)) measurable_snd fun _ h => h).prodMk
    ((Fit.of_meas measurable_fst).prodMk (gain_fit hρ n 0))

lemma cuts_fit (hρ : ρ ∈ Icc (0 : ℝ) 1) (n r : ℕ) :
    Fit Prod.snd (slabCuts ρ (id : Counts → Counts) n r) := by
  refine .pi fun i => ?_
  cases i
  all_goals exact loss_fit hρ .path _ _ (Nat.cast_nonneg _)

end TetrominoDeposition.Sh.Twin
