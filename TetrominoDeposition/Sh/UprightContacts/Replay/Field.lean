/-
Le Chen. I5. Change of the continuation scores after a redraw in one box. Book, Chapter
20. Adapted from Q7.
-/
module

public import TetrominoDeposition.Sh.UprightContacts.Replay.Compare
public import TetrominoDeposition.Sh.UprightContacts.Core.Redraw
public import TetrominoDeposition.Cell.ReplayRedraw
public import TetrominoDeposition.Cell.SlabRedrawReal

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set

namespace TetrominoDeposition.Sh.Upright.Replay

open Graphical IntegerContacts
open Cell (ClockField Tag Bits fieldOf clocksOf left_near)
open Cell.Competition (countsOf countsOf_field deepSet field_path)
open Cell.BoxRedraw (redraw redraw_off)

/-- Counts equal up to a time have the same rings up to that time. -/
lemma ring_congr {n m : Counts} (hn : regular n) (hm : regular m) {j : ℤ} {q u : Time}
    (h : ∀ v ≤ q, n j v = m j v) (hu : u ≤ q) : ring n j u ↔ ring m j u := by
  refine and_congr_right fun hu0 => ?_
  obtain ⟨a, ha, ea⟩ := left_near (hn j).2.1 hu0
  obtain ⟨b, hb, eb⟩ := left_near (hm j).2.1 hu0
  have hv : max a b < u := max_lt ha hb
  rw [← ea _ (le_max_left _ _) hv, ← eb _ (le_max_right _ _) hv, h _ (hv.le.trans hu), h u hu]

/-- The depth test read on the counts. The marks play no role. -/
lemma no_chain {n : Counts} (hn : regular n) (b : Bits) {S Λ : Finset ℤ} {K : ℕ} {q r : Time}
    {A : Tag → Set Time} (hqr : q ≤ r) (hA : ∀ p : Tag, p.1 ∈ Λ → Ioc q r ⊆ A p)
    (hΛ : ∀ i ∈ S, Finset.Icc (i - 4*(K:ℤ)) (i + 4*K) ⊆ Λ)
    (h : fieldOf n b ∉ deepSet S K q r Λ A) : ∀ i ∈ S, ¬ chain n q K i (Ioc q r) := by
  intro i hi hc
  obtain ⟨J, hJ, -⟩ := Cell.Competition.schedule_exists hn q r Λ
  refine h ⟨i, hi, ?_⟩
  rw [Cell.Competition.word_read hn b hqr hA hJ]
  exact (Cell.Competition.depth_word hn b hJ (hΛ i hi)).mp hc

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {N : Ω → Counts}

/-- After the redraw of S × (q,r], unless one of the two fields is deep, the free
scores at any later observation s move by at most top + K − bot. -/
theorem redraw_close (hc : MarkedClocks 1 μ N (fun _ => full)) (hp : PathMaxima)
    (hs : ScoreMaxima) (S Λ : Finset ℤ) (K : ℕ) (A : Tag → Set Time) {q r s : Time}
    (hqr : q ≤ r) (hrs : r ≤ s) (hA : ∀ p : Tag, p.1 ∈ Λ → Ioc q r ⊆ A p)
    (hΛ : ∀ i ∈ S, Finset.Icc (i - 4*((K+1 : ℕ):ℤ)) (i + 4*((K+1 : ℕ):ℤ)) ⊆ Λ) :
    ∀ᵐ w ∂μ.prod μ,
      let x := fieldOf (N w.1) full
      let y := redraw (S : Set ℤ) q r x (fieldOf (N w.2) full)
      x ∉ deepSet S (K+1) q r Λ A → y ∉ deepSet S (K+1) q r Λ A →
      ∀ bot top : ℝ, bot ≤ top → (∀ j ∈ S, bot ≤ continuation (N w.1) q j) →
        (∀ j ∈ S, ∀ z : ℤ, |z - j| ≤ (K : ℤ) → continuation (N w.1) q z ≤ top) →
        ∀ i, |continuation (countsOf y) s i - continuation (N w.1) s i| ≤ top + K - bot := by
  filter_upwards [redraw_good_prefix hc (S : Set ℤ) hqr le_rfl s,
    Cell.Slab.redraw_real hc (S : Set ℤ) hqr r] with w hw hy
  intro x y dx dy bot top hbt low high
  obtain ⟨hn, hm, -, hpre⟩ := hw
  obtain ⟨n', b', hn', -, e⟩ := hy
  change y = fieldOf n' b' at e
  change good (countsOf y) at hm
  change SamePrefix (N w.1) (countsOf y) r s at hpre
  have px := field_path hn.1 full
  have ex : countsOf x = N w.1 := countsOf_field hn.1 full
  have ey : countsOf y = n' := by rw [e, countsOf_field hn'.1]
  have off (j : ℤ) (hj : j ∉ S) : N w.1 j = countsOf y j := by
    rw [← ex]
    funext v
    change x (j,true) v + x (j,false) v = y (j,true) v + y (j,false) v
    rw [show y (j,true) v = x (j,true) v from redraw_off (px (j,true)).1 (by simpa using hj) _ v,
      show y (j,false) v = x (j,false) v from redraw_off (px (j,false)).1 (by simpa using hj) _ v]
  have before (j : ℤ) (v : Time) (hv : v ≤ q) : N w.1 j v = countsOf y j v := by
    rw [← ex]
    change x (j,true) v + x (j,false) v = y (j,true) v + y (j,false) v
    rw [show y (j,true) v = x (j,true) v from
        Cell.Competition.redraw_before hqr (fun p => (px p).1) _ _ hv,
      show y (j,false) v = x (j,false) v from
        Cell.Competition.redraw_before hqr (fun p => (px p).1) _ _ hv]
  have top_close := continuation_close (S := (S : Set ℤ)) hp hs hn hm hqr
    (fun u hu j => ring_congr hn.1 hm.1 (before j) hu.2)
    (fun j hj v _ => by unfold ring; rw [off j (by simpa using hj)])
    (fun j hj => no_chain hn.1 full hqr hA hΛ dx j (by simpa using hj))
    (fun j hj => by
      rw [ey]
      exact no_chain hn'.1 b' hqr hA hΛ (e ▸ dy) j (by simpa using hj))
    hbt (fun j hj => low j (by simpa using hj)) (fun j hj => high j (by simpa using hj))
  exact hpre.continuation_abs hp hs hn hm top_close hrs le_rfl

end TetrominoDeposition.Sh.Upright.Replay
