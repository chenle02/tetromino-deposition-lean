/-
Le Chen. Proof of L:mix-cost: a path between two ages, with either layer
at each end, is a path of the scores on an interval of ages that is as close as we like. Book,
Chapter 19.
-/
module

public import TetrominoDeposition.Mix.Bins.Windows
public import TetrominoDeposition.Mix.Ordinary.Parts
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology

namespace TetrominoDeposition.Mix.Costs

open Graphical PathMotion
open Cell hiding visits
open Ages (Diagram)
open Ordinary (Trail trail_iff_route piece_iff physical_le physical_lt age_of physical_real)
open Ring.Lift (visits seen seen_cons)

lemma visits_finite (cs : List ℤ) (x : ℤ) : (seen x (visits x cs)).Finite :=
  List.finite_toSet _

/-- A walk sees only the launches at its own sites. -/
lemma trail_sites {n : Counts} {m : Bits} {x y q : ℤ} {w : Set Time} {cs : List ℤ}
    (k : Trail n (marks m) x w cs y q) : ∀ {w' : Set Time},
      (∀ u, ∀ a ∈ seen x (visits x cs), ring n a u → (u ∈ w ↔ u ∈ w')) →
        Trail n (marks m) x w' cs y q := by
  induction k with
  | @stop x w no =>
    intro w' h
    refine .stop fun u hu hc => ?_
    exact no u ((h u x (by simp [seen, visits]) (cover_iff.1 hc)).2 hu) hc
  | @step x w u a g c rest y p hu fire hit last read tail ih =>
    intro w' h
    rw [visits, seen_cons] at h
    have hxa : x = a := by
      have h := hit
      rwa [← fire.2, marks, (cell_data _).1, Finset.mem_singleton, sub_eq_zero] at h
    have hr : ring n x u := hxa ▸ fire.1
    refine .step ((h _ _ (mem_insert _ _) hr).1 hu) fire hit (fun v hv hc => ?_) read
      (ih fun v b hb k => ?_)
    · exact last v ((h v x (mem_insert _ _) (cover_iff.1 hc)).2 hv) hc
    · rw [← hxa] at hb
      exact and_congr (h v b (mem_insert_of_mem _ hb) k) Iff.rfl

/-- Before each positive time there is a gap in a finite set of times. -/
lemma gap_below {R : Set Time} (hR : R.Finite) {s t : Time} (h : s < t) :
    ∃ t', s ≤ t' ∧ t' < t ∧ ∀ u ∈ R, t' ≤ u → t ≤ u := by
  have h1 : ∀ᶠ v in 𝓝[<] t, v ∉ R \ {t} :=
    mem_nhdsWithin_of_mem_nhds ((hR.sdiff.isClosed.isOpen_compl).mem_nhds (by simp))
  obtain ⟨l, hl, hs⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' h).1 h1
  obtain ⟨t', h2, h3⟩ := exists_between (max_lt h hl)
  refine ⟨t', (le_max_left _ _).trans h2.le, h3, fun u hu h4 => ?_⟩
  by_contra h5
  exact hs ⟨(le_max_right _ _).trans_lt (h2.trans_le h4), not_le.1 h5⟩ ⟨hu, (not_le.1 h5).ne⟩

variable {S : Type*} [MeasurableSpace S] {X : Diagram S} {ω : S}

/-- Either layer at either end: the path runs on a half-open interval of ages close to its own. -/
theorem piece_runs (hn : regular (X.N ω)) {r f δ : ℝ} (hr : 0 ≤ r) (hrf : r ≤ f) (hδ : 0 < δ)
    {w : Set Time} (hw : Between X r f w) {x y q : ℤ} {V : Set ℤ} (hp : pieceOn X r w x y q V ω) :
    ∃ r' f' : ℝ, 0 ≤ r' ∧ r - δ ≤ r' ∧ r' ≤ r ∧ r' ≤ f' ∧ f - δ ≤ f' ∧ f' ≤ f ∧
      ∃ cs, runs X ω r' f' cs y x q := by
  obtain ⟨cs, k, -⟩ := (piece_iff hw).1 hp
  let Z := seen x (visits x cs)
  let R : Set Time := ⋃ a ∈ Z, {t | t ≤ X.physical f ∧ ring (X.N ω) a t}
  have hR : R.Finite := (visits_finite cs x).biUnion fun a _ => (hn a).2.2.2.1 _
  have hf : 0 ≤ f := hr.trans hrf
  -- the lower end
  obtain ⟨r', r0, r1, r2, r3⟩ : ∃ r' : ℝ, 0 ≤ r' ∧ r - δ ≤ r' ∧ r' ≤ r ∧
      ∀ u ∈ R, (u ∈ w → X.physical r' < u) ∧
        (X.physical r' < u → X.physical r ≤ u ∧ (u = X.physical r → u ∈ w)) := by
    by_cases h : X.physical r ∈ w
    · rcases hr.eq_or_lt with rfl | h0
      · refine ⟨0, le_rfl, by linarith, le_rfl, fun u hu => ⟨fun _ => ?_, fun k =>
          ⟨k.le, fun e => (k.ne' e).elim⟩⟩⟩
        obtain ⟨a, -, -, ha⟩ := mem_iUnion₂.1 hu
        simpa [Diagram.physical] using ha.1
      · have h1 : max 0 (r - δ) < r := max_lt h0 (by linarith)
        obtain ⟨t', k1, k2, k3⟩ := gap_below hR (physical_lt X (le_max_left _ _) h1)
        obtain ⟨c, c1, c2, rfl⟩ := age_of X (le_max_left _ _) h1.le k1 k2.le
        exact ⟨c, (le_max_left _ _).trans c1, (le_max_right _ _).trans c1, c2, fun u hu =>
          ⟨fun m => k2.trans_le (hw.2 m).1, fun m => ⟨k3 u hu m.le, fun e => e ▸ h⟩⟩⟩
    · exact ⟨r, hr, by linarith, le_rfl, fun u _ => ⟨fun m => (hw.2 m).1.lt_of_ne
        fun e => h (e ▸ m), fun m => ⟨m.le, fun e => (m.ne' e).elim⟩⟩⟩
  have inside (u : Time) (hu : u ∈ R) (h1 : X.physical r' < u) (h2 : u < X.physical f) :
      u ∈ w := by
    obtain ⟨k1, k2⟩ := (r3 u hu).2 h1
    rcases k1.eq_or_lt with e | k1
    · exact k2 e.symm
    · exact hw.1 ⟨k1, h2⟩
  -- the upper end
  obtain ⟨f', f0, f1, f2, f3⟩ : ∃ f' : ℝ, r' ≤ f' ∧ f - δ ≤ f' ∧ f' ≤ f ∧
      ∀ u ∈ R, X.physical r' < u → (u ∈ w ↔ u ≤ X.physical f') := by
    by_cases h : X.physical f ∈ w
    · refine ⟨f, r2.trans hrf, by linarith, le_rfl, fun u hu h1 => ⟨fun m => (hw.2 m).2,
        fun h2 => ?_⟩⟩
      rcases h2.eq_or_lt with rfl | h2
      · exact h
      · exact inside u hu h1 h2
    · rcases hrf.eq_or_lt with rfl | hlt
      · refine ⟨r', le_rfl, r1, r2, fun u _ h1 => ⟨fun m => (h ?_).elim, fun m =>
          (h1.not_ge m).elim⟩⟩
        have e := hw.2 m
        rw [Icc_self, mem_singleton_iff] at e
        exact e ▸ m
      · have h1 : max r (f - δ) < f := max_lt hlt (by linarith)
        obtain ⟨t', k1, k2, k3⟩ := gap_below hR (physical_lt X (hr.trans (le_max_left _ _)) h1)
        obtain ⟨c, c1, c2, rfl⟩ := age_of X (hr.trans (le_max_left _ _)) h1.le k1 k2.le
        refine ⟨c, r2.trans ((le_max_left _ _).trans c1), (le_max_right _ _).trans c1, c2,
          fun u hu h1 => ⟨fun m => ?_, fun h2 => inside u hu h1 (h2.trans_lt k2)⟩⟩
        by_contra h2
        have h3 := k3 u hu (not_le.1 h2).le
        exact h (le_antisymm (hw.2 m).2 h3 ▸ m)
  refine ⟨r', f', r0, r1, r2, f0, f1, f2, cs, ?_⟩
  refine (trail_iff_route (Bins.full_Ioc _ _)).1 (trail_sites k fun u a ha hu => ?_)
  constructor
  · intro h
    have hu' : u ∈ R := mem_biUnion ha ⟨(hw.2 h).2, hu⟩
    have h1 := (r3 u hu').1 h
    exact ⟨h1, (f3 u hu' h1).1 h⟩
  · rintro ⟨h1, h2⟩
    have hu' : u ∈ R := mem_biUnion ha ⟨h2.trans (physical_le X f2), hu⟩
    exact (f3 u hu' h1).2 h2

end TetrominoDeposition.Mix.Costs
