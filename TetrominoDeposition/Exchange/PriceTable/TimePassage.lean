/-
Le Chen. Passage invariance under windows with the same ring times, and real-time tools.
-/
module

public import TetrominoDeposition.Exchange.PriceTable.WbMeas
public import TetrominoDeposition.Speed.AffineTails.PiecewiseScore

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Classical

namespace TetrominoDeposition.Exchange.PriceTable

open Graphical Cell
open TetrominoDeposition.Cell TetrominoDeposition.Speed.AffineTails

lemma route_window_congr {n : Counts} {b : Marks} {s s' : Time} {w w' : Set Time}
    (hrel : ∀ v : Time, (∃ a : ℤ, ring n a v) → ((s < v ↔ s' < v) ∧ (v ∈ w ↔ v ∈ w')))
    {A B : ℤ} {cs : List ℤ} {q : ℤ} :
    Route n b s A w cs B q ↔ Route n b s' A w' cs B q := by
  have fwd : ∀ {sA : Time} {wA : Set Time} {csA : List ℤ} {BA qA : ℤ},
      Route n b sA A wA csA BA qA →
      ∀ (sB : Time) (wB : Set Time),
        (∀ v : Time, (∃ a : ℤ, ring n a v) → ((sA < v ↔ sB < v) ∧ (v ∈ wA ↔ v ∈ wB))) →
        Route n b sB A wB csA BA qA := by
    intro sA wA csA BA qA h
    induction h with
    | @stop x wA hnone =>
        intro sB wB hr
        apply Route.stop
        intro u hu hcov
        obtain ⟨a', g, hfire, hfp⟩ := hcov
        have huw : u ∈ wA := (hr u ⟨a', hfire.1⟩).2.mpr hu
        exact hnone u huw ⟨a', g, hfire, hfp⟩
    | @step x wA u a g c rest y z hu fire hit last read tail ih =>
        intro sB wB hr
        have hu' : u ∈ wB := (hr u ⟨a, fire.1⟩).2.mp hu
        have hlast' : ∀ v ∈ wB, cover n b x v → v ≤ u := by
          intro v hv hcov
          obtain ⟨a', g', hfire', hfp⟩ := hcov
          exact last v ((hr v ⟨a', hfire'.1⟩).2.mpr hv) ⟨a', g', hfire', hfp⟩
        have hr_tail : ∀ v : Time, (∃ a' : ℤ, ring n a' v) →
            ((sA < v ↔ sB < v) ∧ (v ∈ Ioo sA u ↔ v ∈ Ioo sB u)) := by
          intro v hv
          refine ⟨(hr v hv).1, ?_⟩
          simp only [Set.mem_Ioo]
          exact and_congr (hr v hv).1 Iff.rfl
        have htail' := ih sB (Ioo sB u) hr_tail
        exact Route.step hu' fire hit hlast' read htail'
  exact ⟨fun h => fwd h s' w' hrel,
    fun h => fwd h s w (fun v hv => ⟨(hrel v hv).1.symm, (hrel v hv).2.symm⟩)⟩

lemma passage_window_congr {n : Counts} {b : Marks} {s s' t t' : Time} {x y : ℤ}
    (hrel : ∀ v : Time, (∃ a : ℤ, ring n a v) → ((s < v ↔ s' < v) ∧ (v ∈ Ioc s t ↔ v ∈ Ioc s' t'))) :
    passage n b s t x y = passage n b s' t' x y := by
  have hw : weightsAt n b s t x y = weightsAt n b s' t' x y := by
    ext q
    simp only [weightsAt, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨cs, hcs⟩
      exact ⟨cs, (route_window_congr hrel).mp hcs⟩
    · rintro ⟨cs, hcs⟩
      exact ⟨cs, (route_window_congr hrel).mpr hcs⟩
  unfold passage
  rw [hw]

lemma route_len_le_of_good {n : Counts} {b : Marks} {a s : Time} {y x : ℤ} {cs : List ℤ} {q : ℤ}
    (hn : good n) (hcs : Route n b a y (Ioc a s) cs x q) :
    cs.length ≤ scoreDepth n y (initialWindow s) .output := by
  obtain ⟨-, -, hfe⟩ := route_bounds _ _ _ _ _ _ _ _ hcs
  have hser : series n a outputs inputs cs.length y (Ioc a s) := by
    exact (hfe .output).1
  have ha0 : (0 : Time) ≤ a := bot_le
  have hs0 : (0 : Time) ≤ s := bot_le
  have hser0 : series n (0 : Time) outputs inputs cs.length y (Ioc (0 : Time) s) :=
    series_start_mono hser ha0 (fun v hv => ⟨lt_of_le_of_lt ha0 hv.1, hv.2⟩)
  have hiff (k : ℕ) : seek .output n outputs inputs (0 : Time) s y k ↔
      k ≤ extent (seek .output n outputs inputs (0 : Time) s y) := by
    apply extent_spec
    · trivial
    · intro i hi
      exact series_drop hi
    · obtain ⟨k0, hk0⟩ := hn.2 (0 : Time) s hs0 y
      refine ⟨k0, ?_⟩
      intro hserk
      apply hk0
      apply (chain_series n (0 : Time) (k0 + 1) y (Ioc (0 : Time) s)).mpr
      exact hserk
  exact (hiff cs.length).mp hser0

lemma weightsAt_eq_of_ring_free_good {n : Counts} {b : Marks} {a1 a2 s : Time} {x y : ℤ}
    (hn : good n) (h12 : a1 ≤ a2) (_hs : a2 ≤ s)
    (hfree : ∀ v : Time, a1 < v → v ≤ a2 → ∀ a₀ : ℤ,
      |a₀ - y| ≤ 4 * (scoreDepth n y (initialWindow s) .output : ℤ) + 4 → ¬ ring n a₀ v) :
    weightsAt n b a1 s x y = weightsAt n b a2 s x y := by
  set m : ℕ := scoreDepth n y (initialWindow s) .output with hm_def
  have hrel : RouteWinRel n b a1 a2 (Ioc a1 s) (Ioc a2 s) (4 * (m : ℤ)) y := by
    refine ⟨by positivity, h12, (fun v hv => hv.1), (fun v hv => hv.1), ?_, ?_, ?_⟩
    · intro v hav
      constructor
      · intro hv
        exact ⟨hav, hv.2⟩
      · intro hv
        exact ⟨h12.trans_lt hv.1, hv.2⟩
    · intro v hv z hz
      exact ⟨hz.1, (lt_of_lt_of_le hz.2 hv.2).le⟩
    · intro x' hx' v hv hva2 hcov
      obtain ⟨a₀, g, fire, hit⟩ := hcov
      have hfp := Finset.mem_Icc.mp (footprint_range g (x' - a₀) hit)
      have hring : ring n a₀ v := fire.1
      have hx'm : |x' - y| ≤ 4 * (m : ℤ) := hx'
      have ha₀_bound : |a₀ - y| ≤ 4 * (m : ℤ) + 4 := by
        rw [abs_le] at hx'm ⊢
        omega
      exact hfree v hv.1 hva2 a₀ ha₀_bound hring
  ext q'
  simp only [weightsAt, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨cs, hcs⟩
    have hlen : cs.length ≤ m := route_len_le_of_good hn hcs
    exact ⟨cs, (route_iff_of_rel a1 a2 (Ioc a1 s) (Ioc a2 s) (Nat.zero_le m) cs y x q' hlen hrel).mp hcs⟩
  · rintro ⟨cs, hcs⟩
    have hlen : cs.length ≤ m := route_len_le_of_good hn hcs
    exact ⟨cs, (route_iff_of_rel a1 a2 (Ioc a1 s) (Ioc a2 s) (Nat.zero_le m) cs y x q' hlen hrel).mpr hcs⟩


lemma passage_eq_of_ring_free_good {n : Counts} {b : Marks} {a1 a2 s : Time} {x y : ℤ}
    (hn : good n) (h12 : a1 ≤ a2) (hs : a2 ≤ s)
    (hfree : ∀ v : Time, a1 < v → v ≤ a2 → ∀ a₀ : ℤ,
      |a₀ - y| ≤ 4 * (scoreDepth n y (initialWindow s) .output : ℤ) + 4 → ¬ ring n a₀ v) :
    passage n b a1 s x y = passage n b a2 s x y := by
  unfold passage
  rw [weightsAt_eq_of_ring_free_good hn h12 hs hfree]

lemma passage_eq_all_of_no_ring_good {n : Counts} {b : Marks} {t : Time} {J : Finset ℤ} {u1 u2 : ℝ}
    (hn : good n) (hu10 : 0 ≤ u1) (hu12 : u1 ≤ u2) (hu2t : u2 ≤ (t : ℝ))
    (hno : ∀ r ∈ ringTimesSet n t J, ¬ (u1 < r ∧ r ≤ u2)) :
    ∀ (x : ℤ) (y : ℤ), y ∈ J →
      passage n b (Real.toNNReal u1) t x y = passage n b (Real.toNNReal u2) t x y := by
  have hu20 : 0 ≤ u2 := le_trans hu10 hu12
  have hc12 : (Real.toNNReal u1 : Time) ≤ Real.toNNReal u2 := by
    apply (NNReal.coe_le_coe).mp
    rw [Real.coe_toNNReal u1 hu10, Real.coe_toNNReal u2 hu20]
    exact hu12
  have hc2t : (Real.toNNReal u2 : Time) ≤ t := by
    apply (NNReal.coe_le_coe).mp
    rw [Real.coe_toNNReal u2 hu20]
    exact hu2t
  intro x y hyJ
  apply passage_eq_of_ring_free_good hn hc12 hc2t
  intro v hv1 hv2 a₀ ha₀ hring
  have hv_le_t : v ≤ t := le_trans hv2 hc2t
  have ha_mem : a₀ ∈ coneAnchors n t J := by
    apply coneAnchors_mem hyJ
    exact ha₀
  have hvr : (v : ℝ) ∈ ringTimesSet n t J := by
    refine ⟨v, ⟨hv_le_t, a₀, ha_mem, hring⟩, rfl⟩
  have hlt1 : u1 < (v : ℝ) := by
    have h1 : ((Real.toNNReal u1 : Time) : ℝ) < (v : ℝ) := by exact_mod_cast hv1
    rwa [Real.coe_toNNReal u1 hu10] at h1
  have hle2 : (v : ℝ) ≤ u2 := by
    have h1 : (v : ℝ) ≤ ((Real.toNNReal u2 : Time) : ℝ) := by exact_mod_cast hv2
    rwa [Real.coe_toNNReal u2 hu20] at h1
  exact hno (v : ℝ) hvr ⟨hlt1, hle2⟩

end TetrominoDeposition.Exchange.PriceTable
