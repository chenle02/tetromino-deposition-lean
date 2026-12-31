/-
Le Chen. Helper 1 of `Mix/SlabToolsTarget.lean`: from one site all sites
within m are reached in a duration at least 2m. The reach is an ordered event of the E clocks, its
length is Poisson, and a path of the marked line is a path of the sticky layer.
-/
module

public import TetrominoDeposition.Mix.SlabBlocks
public import TetrominoDeposition.Mix.Bridge
public import TetrominoDeposition.Cell.ReachClosure
public import TetrominoDeposition.Cell.ReachByCuts
public import TetrominoDeposition.Ring.Join.LastStage

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set
open scoped ENNReal NNReal

namespace TetrominoDeposition.Mix

open Graphical (Counts Time good)
open Ages (Diagram)
open Cell (Bits ClockField Tag clocksOf fieldOf region stair TrialCut trialTime canReach marks
  outward reflectCounts reflectBits)
open Cell.SpatialTest Cell.BoxRedraw

/-- The ordered event reads the sites it visits, after the time a. -/
lemma stair_local {Z : Set ℤ} {a b : Time} (k : ℕ) (f : ℕ → ℤ) (hf : ∀ j < k, f j ∈ Z) (t : Time)
    (ht : t ≤ b) : IsLocal (strip Z a b) {x | stair x a k f t} := by
  induction k generalizing f t with
  | zero => exact ⟨univ,MeasurableSet.univ,by ext x; simp [stair]⟩
  | succ k ih =>
    have e : {x : ClockField | stair x a (k+1) f t} = ⋃ q : TrialCut a t,
        ⋂ i : Bool, (if i then {x | stair x a k (f ∘ Nat.succ) (trialTime q)} else
          {x | x (f 0,true) (trialTime q) < x (f 0,true) t}) := by
      ext x
      simp only [stair, mem_ofPred_eq, mem_iUnion, mem_iInter, Bool.forall_bool, ite_true,
        Bool.false_eq_true, ite_false]
      exact exists_congr fun q => and_comm
    rw [e]
    refine IsLocal.iUnion fun q => local_all fun i => ?_
    have hq := q.2
    cases i with
    | true =>
      exact ih _ (fun j hj => hf (j+1) (by omega)) _ (hq.2.le.trans ht)
    | false =>
      refine ⟨{o | 0 < o ((f 0,true),trialTime q,t)},
        measurableSet_lt measurable_const (measurable_pi_apply _),?_⟩
      ext x
      simp only [Bool.false_eq_true, ite_false, mem_ofPred_eq, mem_preimage]
      rw [region_strip (p := (f 0,true)) (hf 0 (by omega)) x hq.1.le hq.2.le ht]
      exact Nat.sub_pos_iff_lt.symm

lemma local_compl {A : Tag → Set Time} {F : Set ClockField} (h : IsLocal A F) :
    IsLocal A Fᶜ := by
  obtain ⟨D,hD,rfl⟩ := h
  exact ⟨Dᶜ,hD.compl,rfl⟩

lemma stair_mirror (x : ClockField) (a : Time) (k : ℕ) (f : ℕ → ℤ) (t : Time) :
    stair (fun p => x (-p.1,p.2)) a k f t ↔ stair x a k (fun j => -f j) t := by
  induction k generalizing f t with
  | zero => exact Iff.rfl
  | succ k ih => exact exists_congr fun q => and_congr (ih _ _) Iff.rfl

variable {n : Counts} {b : Bits} {s t : Time}

lemma reaches_left_iff (hn : good (reflectCounts n)) (hst : s ≤ t) (k : ℕ) (y : ℤ) :
    k ≤ outward false n b s t y ↔ stair (fieldOf n b) s k (fun j => y - j) t := by
  rw [Cell.outward_reflect, ← Cell.right_spec hn hst,
    Cell.reaches_right_iff hn hst]
  change stair (fun p => fieldOf n b (-p.1,p.2)) s k _ t ↔ _
  rw [stair_mirror]
  have : (fun j : ℕ => -(-y + (j:ℤ))) = fun j : ℕ => y - (j:ℤ) := by funext j; ring
  rw [this]

variable {S : Type*} [MeasurableSpace S] (X : Diagram S)

/-- A reached site is the end of a path of the sticky layer. -/
lemma route_of_reach (hn : good n) {s t : Time} (hst : s ≤ t) {ω : S} (hω : n = X.N ω) {z y : ℤ}
    (h : canReach n (X.B ω) (X.physical s) (X.physical t) z y) :
    ∃ (c : List ℤ) (q : ℝ), NoiseRoute X.d (eClocks X ω) (sNoise X ω) s true t y c z q := by
  subst hω
  have hφ := phys_mono X hst
  obtain ⟨p,-,cs,hr⟩ := Cell.optimal_weight hn hφ h
  obtain ⟨c,hc⟩ := Bridge.to_noise (d := X.d) (κ := Bridge.slip X) hn.1 hr true _
    (by simp [window]) hφ (by simp)
  have hE (i : ℤ) := (((Cell.decomposition _ hn.1 (X.B ω)).2 true).1 i).2.2.1
  have hW := Bridge.plain_cadlag hn.1 (X.B ω) X.d (Bridge.slip X)
  rw [Bridge.clock_eq, Bridge.clock_eq] at hc
  rw [Bridge.eClocks_eq, Bridge.sNoise_eq]
  exact ⟨c,_,(Bridge.route_iff (Bridge.clock X) hE hW).2 hc⟩

/-- The mean of the reach. -/
lemma reach_mean {s t : Time} (hst : s ≤ t) :
    Cell.fraction X.α * (X.physical t - X.physical s) = t - s := by
  apply NNReal.coe_injective
  rw [NNReal.coe_mul, NNReal.coe_sub (phys_mono X hst), NNReal.coe_sub hst]
  have h (u : Time) : ((X.physical u : Time) : ℝ) = u / X.α :=
    Real.coe_toNNReal _ (div_nonneg u.coe_nonneg X.pos.le)
  change (X.α:ℝ) * (((X.physical t : Time) : ℝ) - ((X.physical s : Time) : ℝ)) = _
  rw [h, h, ← sub_div, mul_div_cancel₀ _ X.pos.ne']

lemma short_reach {s t : Time} (hst : s ≤ t) (y : ℤ) (e : Bool) {m : ℕ}
    (hm : 2 * (m:ℝ) ≤ (t:ℝ) - s) :
    X.law {ω | outward e (X.N ω) (X.B ω) (X.physical s) (X.physical t) y < m} ≤
      ENNReal.ofReal (Real.exp (-((t:ℝ) - s) / 8)) := by
  have law := ((Cell.cellReach.2 X.α X.pos S X.law X.N X.B X.clocks).1 _ _
    (phys_mono X hst) y e).1
  rw [reach_mean X hst] at law
  have tail := Ring.Join.poisson_lower (t - s) m (by rw [NNReal.coe_sub hst]; linarith)
  rw [NNReal.coe_sub hst] at tail
  calc _ ≤ X.law ((fun ω => outward e (X.N ω) (X.B ω) (X.physical s) (X.physical t) y) ⁻¹'
          {j | j ≤ m}) := measure_mono (by
          intro ω hω
          simp only [mem_ofPred_eq, mem_preimage] at hω ⊢
          exact hω.le)
    _ = poissonMeasure (t - s) {j | j ≤ m} := by
        rw [← law.map_eq, Measure.map_apply_of_aemeasurable law.aemeasurable (.of_discrete)]
    _ ≤ _ := by
        rw [← ENNReal.ofReal_toReal (measure_ne_top (poissonMeasure (t - s)) {j | j ≤ m})]
        exact ENNReal.ofReal_le_ofReal (tail.trans_eq (by ring_nf))

theorem reachTest.{v} : ReachTest.{v} := by
  intro S _ X i s t m hst hm
  have hφ := phys_mono X hst
  let R : Set ClockField := {x | stair x (X.physical s) m (fun j => i + j) (X.physical t)}
  let L : Set ClockField := {x | stair x (X.physical s) m (fun j => i - j) (X.physical t)}
  have hR : IsLocal (strip (closeSites i m) (X.physical s) (X.physical t)) R :=
    stair_local m _ (fun j hj => by
      have : (j:ℝ) ≤ m := by exact_mod_cast hj.le
      simp only [closeSites, mem_ofPred_eq, Int.cast_add, Int.cast_natCast, add_sub_cancel_left]
      rwa [abs_of_nonneg (Nat.cast_nonneg j)]) _ le_rfl
  have hL : IsLocal (strip (closeSites i m) (X.physical s) (X.physical t)) L :=
    stair_local m _ (fun j hj => by
      have : (j:ℝ) ≤ m := by exact_mod_cast hj.le
      simp only [closeSites, mem_ofPred_eq, Int.cast_sub, Int.cast_natCast]
      rwa [show (i:ℝ) - j - i = -j by ring, abs_neg, abs_of_nonneg (Nat.cast_nonneg j)]) _ le_rfl
  have right {ω : S} (hg : good (X.N ω)) : clocksOf X.N X.B ω ∈ R ↔
      m ≤ outward true (X.N ω) (X.B ω) (X.physical s) (X.physical t) i :=
    (Cell.reaches_right_iff hg hφ m i).symm.trans (Cell.right_spec hg hφ)
  have left {ω : S} (hg : good (reflectCounts (X.N ω))) : clocksOf X.N X.B ω ∈ L ↔
      m ≤ outward false (X.N ω) (X.B ω) (X.physical s) (X.physical t) i :=
    (reaches_left_iff hg hφ m i).symm
  have mirror : ∀ᵐ ω ∂X.law, good (reflectCounts (X.N ω)) := by
    filter_upwards [Cell.search_event (Cell.reflect_inputs X.clocks).1] with ω hω
    exact hω.1
  refine ⟨Rᶜ ∪ Lᶜ,(local_compl hR).union (local_compl hL),?_,?_⟩
  · calc _ ≤ X.law ({ω | outward true (X.N ω) (X.B ω) (X.physical s) (X.physical t) i < m} ∪
            {ω | outward false (X.N ω) (X.B ω) (X.physical s) (X.physical t) i < m}) := by
          refine measure_mono_ae ?_
          filter_upwards [Cell.search_event X.clocks.1, mirror] with ω hg hg' hω
          exact hω.imp (fun h => not_le.1 (mt (right hg.1).2 h))
            (fun h => not_le.1 (mt (left hg').2 h))
      _ ≤ _ := (measure_union_le _ _).trans
          (add_le_add (short_reach X hst i true hm) (short_reach X hst i false hm))
      _ = _ := by
          rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le, two_mul]
  · filter_upwards [Cell.search_event X.clocks.1, mirror] with ω hg hg' hω z hz
    rw [mem_union, not_or, mem_compl_iff, mem_compl_iff, not_not, not_not] at hω
    have h1 := (right hg.1).1 hω.1
    have h2 := (left hg').1 hω.2
    have hz' : |z - i| ≤ (m:ℤ) := by exact_mod_cast hz
    obtain ⟨h3,h4⟩ := abs_le.1 hz'
    exact route_of_reach X hg.1 hst rfl ((Cell.reach_interval hg.1 hφ).2 ⟨by omega,by omega⟩)

end TetrominoDeposition.Mix
