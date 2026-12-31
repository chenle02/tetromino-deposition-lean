/- Le Chen. T:sh-order. -/
module

public import TetrominoDeposition.Sh.AnchorLawsProof
public import TetrominoDeposition.Cell.ReachClosure
public import TetrominoDeposition.Cell.EndpointSet

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Sh.Anchor

open Graphical Cell

variable {n : Counts} {ρ u v : ℝ} {w : Window} {x y z : ℤ} {side : EndFixed}
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {N : Ω → Counts}

lemma best_reach {s t : Time} :
    best ρ n full s t x y ≠ ⊥ ↔ canReach n full s t x y := by
  rw [ne_eq,best_bot,canReach,ne_eq,passage_bot,← not_nonempty_iff_eq_empty,
    ← not_nonempty_iff_eq_empty,not_not,not_not]
  constructor
  · rintro ⟨_,cs,⟨q,h⟩,_⟩
    exact ⟨q,cs,h⟩
  · rintro ⟨q,cs,h⟩
    exact ⟨_,cs,⟨q,h⟩,rfl⟩

/-- From a fixed input all outputs between two reached outputs are reached. -/
lemma output_left (hn : good n) {s t : Time} (hst : s ≤ t) (h : canReach n full s t x y)
    (hy : z < y) (hx : x ≤ z) : canReach n full s t x z := by
  obtain ⟨p,_,cs,hp⟩ := optimal_weight hn hst h
  obtain ⟨q,_,ds,hq⟩ := optimal_weight hn hst (stay_reaches hn full hst z)
  obtain ⟨_,_,_,_,h₁,_,_⟩ := Exchange.exchangeStarts n (marks full) hn.1 s t hst
    z y hy ds cs z x q p hq hp hx
  exact .of_route h₁

lemma interval_int {A : Set ℤ} (hf : A.Finite) (h0 : (0:ℤ) ∈ A)
    (hr : ∀ i ∈ A, ∀ j, 0 ≤ j → j ≤ i → j ∈ A) (hl : ∀ i ∈ A, ∀ j, j ≤ 0 → i ≤ j → j ∈ A) :
    A = Icc (-(((-sInf A).toNat : ℕ) : ℤ)) ((sSup A).toNat : ℕ) := by
  have hs := Int.csSup_mem ⟨0,h0⟩ hf.bddAbove
  have hi := Int.csInf_mem ⟨0,h0⟩ hf.bddBelow
  have hs0 := le_csSup hf.bddAbove h0
  have hi0 := csInf_le hf.bddBelow h0
  rw [Int.toNat_of_nonneg hs0,Int.toNat_of_nonneg (neg_nonneg.mpr hi0),neg_neg]
  ext i
  constructor
  · intro h
    exact ⟨csInf_le hf.bddBelow h,le_csSup hf.bddAbove h⟩
  · rintro ⟨h₁,h₂⟩
    rcases le_total 0 i with h | h
    · exact hr _ hs i h h₂
    · exact hl _ hi i h h₁

lemma reach_icc (hn : good n) (he : exactDepth n) (side : EndFixed) (w : Window) (z : ℤ) :
    anchorReach ρ side n w z =
      Icc (-(reachLeft ρ side n w z : ℤ)) (reachRight ρ side n w z) := by
  have hw := w.property
  have hz := stay_reaches hn full hw z
  cases side with
  | output =>
    have e (i : ℤ) : i ∈ anchorReach ρ .output n w z ↔ canReach n full w.val.1 w.val.2 (z+i) z :=
      best_reach
    refine interval_int ?_ ((e 0).mpr (by simpa using hz)) ?_ ?_
    · refine ((starts_finite (b:=marks full) (y:=z) hn hw).preimage
        (add_right_injective z).injOn).subset fun i hi => (e i).mp hi
    · intro i hi j h0 hj
      rw [e] at hi ⊢
      rcases h0.eq_or_lt with rfl | h0
      · simpa using hz
      · exact (reach_cross hn hw hi (by omega) (by omega)).1
    · intro i hi j h0 hj
      rw [e] at hi ⊢
      rcases h0.eq_or_lt with rfl | h0
      · simpa using hz
      · exact reach_cross_left hn hw hi (by omega) (by omega)
  | input =>
    have e (i : ℤ) : i ∈ anchorReach ρ .input n w z ↔ canReach n full w.val.1 w.val.2 z (z+i) :=
      best_reach
    refine interval_int ?_ ((e 0).mpr (by simpa using hz)) ?_ ?_
    · refine ((ends_finite (b:=marks full) (x:=z) hn he hw).preimage
        (add_right_injective z).injOn).subset fun i hi => (e i).mp hi
    · intro i hi j h0 hj
      rw [e] at hi ⊢
      rcases hj.eq_or_lt with rfl | hj
      · exact hi
      · exact output_left hn hw hi (by omega) (by omega)
    · intro i hi j h0 hj
      rw [e] at hi ⊢
      rcases hj.eq_or_lt with rfl | hj
      · exact hi
      · exact (reach_cross hn hw hi (by omega) (by omega)).2

lemma reach_right_iff (hρ : ρ ∈ Icc (0 : ℝ) 1) (hn : good n) (he : exactDepth n) (k : ℕ) :
    k ≤ reachRight ρ side n w z ↔ 0 ≤ fan ρ n w z side k := by
  have h : (k:ℤ) ∈ anchorReach ρ side n w z ↔ 0 ≤ fan ρ n w z side k := pair_path hρ
  rw [← h,reach_icc hn he,mem_Icc]
  omega

lemma reach_left_iff (hρ : ρ ∈ Icc (0 : ℝ) 1) (hn : good n) (he : exactDepth n) (k : ℕ) :
    k ≤ reachLeft ρ side n w z ↔ 0 ≤ fan ρ n w z side (-k) := by
  have h : (-k:ℤ) ∈ anchorReach ρ side n w z ↔ 0 ≤ fan ρ n w z side (-k) := pair_path hρ
  rw [← h,reach_icc hn he,mem_Icc]
  omega

/-- A count is determined in law by the laws of the values that test it. -/
lemma law_by_tests {R R' : Ω → ℕ} {f g : ℕ → Ω → ℝ} {μ : Measure ℕ} [IsProbabilityMeasure μ]
    (hd : ∀ k, IdentDistrib (f k) (g k) P P) (hR : ∀ᵐ ω ∂P, ∀ k, k ≤ R ω ↔ 0 ≤ f k ω)
    (hR' : ∀ᵐ ω ∂P, ∀ k, k ≤ R' ω ↔ 0 ≤ g k ω) (h : HasLaw R' μ P) : HasLaw R μ P := by
  have e (k : ℕ) : {ω | k ≤ R ω} =ᵐ[P] f k ⁻¹' Ici 0 := by
    filter_upwards [hR] with ω hω
    exact hω k
  have e' (k : ℕ) : {ω | k ≤ R' ω} =ᵐ[P] g k ⁻¹' Ici 0 := by
    filter_upwards [hR'] with ω hω
    exact hω k
  have hm : AEMeasurable R P := (nullMeasurable_of_Ici fun k =>
    ((hd k).aemeasurable_fst.nullMeasurable measurableSet_Ici).congr (e k).symm).aemeasurable
  have : IsProbabilityMeasure (P.map R) :=
    (Measure.isProbabilityMeasure_map_iff hm).mpr inferInstance
  refine ⟨hm,Measure.ext_of_Ici _ _ fun k => ?_⟩
  rw [Measure.map_apply_of_aemeasurable hm measurableSet_Ici,← h.map_eq,
    Measure.map_apply_of_aemeasurable h.aemeasurable measurableSet_Ici]
  exact (measure_congr (e k)).trans (((hd k).measure_mem_eq measurableSet_Ici).trans
    (measure_congr (e' k)).symm)

theorem anchorReaches.{v} : AnchorReaches.{v} := by
  intro ρ hρ
  refine ⟨fun n hn he side w z => reach_icc hn he side w z,?_⟩
  intro S _ P _ N h side w z
  have hρ' := unit_mem hρ
  have ev := search_event h
  have hw := w.property
  have hf : fraction 1 * (w.val.2 - w.val.1) = span w := by
    rw [show fraction 1 = 1 from rfl,one_mul,span]
  have right := outward_law (full_marked h) hw z true
  have left := outward_law (full_marked h) hw z false
  rw [hf] at right left
  have tr : ∀ᵐ ω ∂P, ∀ k : ℕ, k ≤ outward true (N ω) full w.val.1 w.val.2 z ↔
      0 ≤ pairValue ρ (N ω) w (z+k) z := by
    filter_upwards [ev] with ω e k
    rw [← pair_path hρ',best_reach]
    exact (right_spec e.1 hw).symm
  have tl : ∀ᵐ ω ∂P, ∀ k : ℕ, k ≤ outward false (N ω) full w.val.1 w.val.2 z ↔
      0 ≤ pairValue ρ (N ω) w (z+-k) z := by
    filter_upwards [ev] with ω e k
    rw [← pair_path hρ',best_reach]
    exact (left_spec e.1 hw).symm
  have laws := (anchorLaws ρ hρ S P N h).2.2.2 w
  have hp (x y : ℤ) : AEMeasurable (fun ω => pairValue ρ (N ω) w x y) P :=
    (laws x y).aemeasurable_fst
  constructor
  · refine law_by_tests (f := fun k ω => fan ρ (N ω) w z side k)
      (g := fun k ω => pairValue ρ (N ω) w (z+k) z) (fun k => ?_)
      (ev.mono fun ω e => reach_right_iff hρ' e.1 e.2) tr right
    cases side
    · exact IdentDistrib.refl (hp _ _)
    · exact laws _ _
  · refine law_by_tests (f := fun k ω => fan ρ (N ω) w z side (-k))
      (g := fun k ω => pairValue ρ (N ω) w (z+-k) z) (fun k => ?_)
      (ev.mono fun ω e => reach_left_iff hρ' e.1 e.2) tl left
    cases side
    · exact IdentDistrib.refl (hp _ _)
    · exact laws _ _

end TetrominoDeposition.Sh.Anchor
