/-
Le Chen. The ordinary steps of the telescoped gain as a sum over the timed launches of the
clock field, one sum per site and mark, in the form of `Insertion`. Book, Chapter 15.
-/
module

public import TetrominoDeposition.Cell.IncrementLaunches
public import TetrominoDeposition.Cell.ColourJumps
public import TetrominoDeposition.Cell.InsertTarget

@[expose] public section
noncomputable section

open Function Set

namespace TetrominoDeposition.Cell

open Graphical

/-! ### Counting the launches of one mark -/

lemma tally_lt (e : Bool) (b : ℕ → Bool) {j N : ℕ} (hj : j < N) (he : b j = e) :
    tally e b j < tally e b N := by
  have h2 : tally e b (j+1) ≤ tally e b N := tally_mono e b hj
  rw [tally_step] at h2
  simp only [he, ite_true] at h2
  omega

lemma tally_onto (e : Bool) (b : ℕ → Bool) (N : ℕ) {k : ℕ} (hk : k < tally e b N) :
    ∃ j < N, b j = e ∧ tally e b j = k := by
  induction N with
  | zero => cases e <;> simp [tally, pick, splitCount, hits] at hk
  | succ N ih =>
    rw [tally_step] at hk
    by_cases hlt : k < tally e b N
    · obtain ⟨j, hj, h⟩ := ih hlt
      exact ⟨j, by omega, h⟩
    · by_cases he : b N = e
      · simp only [he, ite_true] at hk
        exact ⟨N, by omega, he, by omega⟩
      · simp only [he, ite_false, add_zero] at hk
        omega

/-- Each launch at a site is the k-th launch of its mark, k the number of
earlier launches of that mark. -/
lemma sum_by_mark {M : Type*} [AddCommMonoid M] (b : ℕ → Bool) (N : ℕ) (H : Bool → ℕ → M) :
    ∑ j ∈ Finset.range N, H (b j) (tally (b j) b j) =
      ∑ e : Bool, ∑ k ∈ Finset.range (tally e b N), H e k := by
  rw [← Finset.sum_fiberwise (Finset.range N) b]
  refine Finset.sum_congr rfl fun e _ => ?_
  refine Finset.sum_nbij (fun j => tally e b j) ?_ ?_ ?_ ?_
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_range] at hj
    exact Finset.mem_range.mpr (tally_lt e b hj.1 hj.2)
  · intro j hj j' hj' h
    simp only [Finset.coe_filter, Finset.mem_range, mem_ofPred_eq] at hj hj'
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hl | hl
    · exact (tally_lt e b hl hj.2).ne h
    · exact (tally_lt e b hl hj'.2).ne h.symm
  · intro k hk
    obtain ⟨j, hj, he, rfl⟩ := tally_onto e b N (Finset.mem_range.mp hk)
    exact ⟨j, by simp [hj, he], rfl⟩
  · intro j hj
    simp only [Finset.mem_filter] at hj
    rw [hj.2]

/-- The key (i, j) with mark e is launch number `tally e … j` of the stream
(i, e) of the field, at the same time. -/
lemma point_key {n : Counts} (hn : regular n) (B : Bits) {i : ℤ} {j : ℕ} {t : Time}
    (hj : j < n i t) :
    let e := B (i,j)
    let k := tally e (fun l => B (i,l)) j
    k < fieldOf n B (i,e) t ∧ point (fieldOf n B) (i,e) t k = stamp n t (i,j) := by
  intro e k
  obtain ⟨hr, hl⟩ := arrival_spec hn hj
  have hv : arrival n i t j ≤ t := arrival_horizon _ _ _ _
  have hrs : ring (stream e n B) i (arrival n i t j) := (stream_ring hn B e).mpr ⟨hr, by rw [hl]⟩
  have hreg := ((decomposition n hn B).2 e).1
  obtain ⟨h1, h2⟩ := arrival_of_ring hreg hrs hv
  have hk : leftLim (stream e n B i) (arrival n i t j) = k := by
    rw [stream_left hn B e hr.1, hl]
  rw [hk] at h1 h2
  exact ⟨h1, h2⟩

namespace Competition

variable {n : Counts} {B : Bits} {t : Time}

lemma sum_index {M : Type*} [AddCommMonoid M] (f : Key → M) (J : List Key) :
    ∑ m ∈ Finset.range J.length, f J[m]! = (J.map f).sum := by
  induction J with
  | nil => simp
  | cons z J ih =>
    rw [List.length_cons, Finset.sum_range_succ', List.map_cons, List.sum_cons, ← ih, add_comm]
    simp

/-- A sum over the schedule of (0, t] is a sum over sites and indices. -/
lemma sum_schedule {M : Type*} [AddCommMonoid M] (hn : regular n) {Λ : Finset ℤ} {J : List Key}
    (g : schedule n Λ 0 t J) (f : Key → M) :
    (J.map f).sum = ∑ i ∈ Λ, ∑ j ∈ Finset.range (n i t), f (i,j) := by
  have hnd : J.Nodup := g.2.imp fun h => (ne_of_lt h).symm ∘ congrArg (stamp n t)
  rw [← List.sum_toFinset f hnd]
  have hJ : J.toFinset = activeSlots Λ 0 t n := by
    ext z
    rw [List.mem_toFinset, g.1 z, mem_activeSlots]
  rw [hJ, activeSlots, Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_image (fun a _ b _ h => (Prod.ext_iff.mp h).2), (hn i).1, Finset.range_eq_Ico]
  · intro i _ i' _ hne
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro z hz hz'
    simp only [Finset.mem_image] at hz hz'
    obtain ⟨_, _, rfl⟩ := hz
    obtain ⟨_, _, h⟩ := hz'
    exact hne (congrArg Prod.fst h).symm

variable (d : ℤ) (L : ℕ) [NeZero L]

/-- Step 1 of 2b: the gain of the box word is the sum, over the ordinary
sites of the box, both marks and every launch of the field at that site and
mark up to t, of `launchTerm` at the launch time, plus the steps at the extra
clock (nonnegative, and zero while the vacancy is inside the box). -/
theorem gain_launches (hn : regular n) (B : Bits) (t : Time) (y : ℤ) (hy : 1 ≤ y) (b : ℝ) :
    let J := boxSched d L n 0 t
    let w := supplied d L n B t
    let G := fun m => inserted d L (runPair y 0 b) w flat m -
      inserted d L (runPair y 0 b) w flat (m+1)
    gain y 0 b d L w =
      (∑ i ∈ Finset.Ico d (d+L-1), ∑ e : Bool, ∑ k ∈ Finset.range (fieldOf n B (i,e) t),
        launchTerm d L y b n B t (point (fieldOf n B) (i,e) t k) i e) +
      ∑ m ∈ Finset.range J.length, if J[m]!.1 < d+L-1 then 0 else G m := by
  intro J w G
  have g := boxSched_spec d L hn 0 t
  have hlen : w.length = J.length := by
    rw [show w = (letters B J).map (dec d L) from supplied_boxWord d L hn B t]
    simp [letters]
  let f : Key → ℝ := fun z =>
    if z.1 < d+L-1 then launchTerm d L y b n B t (stamp n t z) z.1 (B z) else 0
  have hsplit : ∀ m ∈ Finset.range J.length,
      G m = f J[m]! + if J[m]!.1 < d+L-1 then 0 else G m := by
    intro m hm
    have hm' : m < J.length := Finset.mem_range.mp hm
    rw [getElem!_pos J m hm']
    by_cases hi : J[m].1 < d+L-1
    · simp only [f, hi, ite_true, add_zero]
      exact step_launch d L hn B t y b m hm' hi
    · simp only [f, hi, ite_false, zero_add]
  rw [gain_telescope d L y hy b w, hlen, Finset.sum_congr rfl hsplit, Finset.sum_add_distrib,
    sum_index, sum_schedule hn g]
  congr 1
  -- the ordinary sites, by mark
  have hL : 0 < L := Nat.pos_of_ne_zero (NeZero.ne L)
  have hΛ : Finset.Ico d (d+L) = insert (d+L-1) (Finset.Ico d (d+L-1)) := by
    ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
  rw [hΛ, Finset.sum_insert (by simp only [Finset.mem_Ico]; omega)]
  have hlast : ∑ j ∈ Finset.range (n (d+L-1) t), f (d+L-1, j) = 0 :=
    Finset.sum_eq_zero fun j _ => by simp [f]
  rw [hlast, zero_add]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i < d+L-1 := (Finset.mem_Ico.mp hi).2
  have hfi : ∀ j ∈ Finset.range (n i t), f (i,j) =
      (fun e k => launchTerm d L y b n B t (point (fieldOf n B) (i,e) t k) i e)
        (B (i,j)) (tally (B (i,j)) (fun l => B (i,l)) j) := by
    intro j hj
    simp only [f, hi', ite_true]
    rw [(point_key hn B (Finset.mem_range.mp hj)).2]
  rw [Finset.sum_congr rfl hfi, sum_by_mark (fun l => B (i,l)) (n i t)
    (fun e k => launchTerm d L y b n B t (point (fieldOf n B) (i,e) t k) i e)]
  rfl

end Competition

end TetrominoDeposition.Cell
