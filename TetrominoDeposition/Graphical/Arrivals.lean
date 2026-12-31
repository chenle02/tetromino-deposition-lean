/-
At a fixed observation horizon, read ordered launch times from countably
many coordinates of a stopped record. The horizon pads unused indices.
-/
module

public import TetrominoDeposition.Graphical.Regular

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Filter Set
open scoped NNReal Topology

namespace TetrominoDeposition.Graphical

variable {n : Counts} {a : ℤ} {s t : Time} {i : ℕ}

/-- Zero-based index. Only indices strictly below n a t are used. -/
def arrival (n : Counts) (a : ℤ) (t : Time) (i : ℕ) : Time :=
  ⨅ k, if i < n a (min (CountingPath.d k) t) then min (CountingPath.d k) t else t

lemma measurable_arrival (a : ℤ) (t : Time) (i : ℕ) :
    Measurable (fun n => arrival n a t i) := by
  unfold arrival
  refine Measurable.iInf fun k => Measurable.ite ?_ measurable_const measurable_const
  exact measurableSet_lt measurable_const ((measurable_pi_apply _).eval)

lemma arrival_stopped (n : Counts) (b : Marks) (a : ℤ) (t : Time) (i : ℕ) :
    arrival (stopped n b t).1 a t i = arrival n a t i := by
  simp [arrival, stopped]

lemma arrival_horizon (n : Counts) (a : ℤ) (t : Time) (i : ℕ) :
    arrival n a t i ≤ t := by
  refine (ciInf_le (OrderBot.bddBelow _) 0).trans ?_
  split
  · exact min_le_right _ _
  · exact le_rfl

lemma arrival_le (hn : Monotone (n a)) (hi : i < n a s) :
    arrival n a t i ≤ s := by
  rcases le_or_gt t s with h | h
  · exact (arrival_horizon n a t i).trans h
  refine le_of_forall_gt_imp_ge_of_dense fun u hu => ?_
  obtain ⟨k, hk, hk'⟩ := CountingPath.sample_between (lt_min hu h)
  refine (ciInf_le (OrderBot.bddBelow _) k).trans ?_
  rw [min_eq_left (le_of_lt (lt_of_lt_of_le hk' (min_le_right _ _))),
    ite_eq_left (hi.trans_le (hn hk.le))]
  exact (hk'.le.trans (min_le_left _ _))

lemma before_arrival (h : regular n) (hi : i < n a t) (hs : n a s ≤ i) :
    s < arrival n a t i := by
  have hm := (h a).2.1
  have hst : s < t := lt_of_not_ge fun hts => hi.not_ge ((hm hts).trans hs)
  have event : ∀ᶠ r in 𝓝[>] s, n a r = n a s := by
    have hc : Tendsto (n a) (𝓝[>] s) (𝓝 (n a s)) :=
      (h a).2.2.1.isRightContinuous s
    rwa [nhds_discrete, tendsto_pure] at hc
  obtain ⟨r, hr, eq⟩ := (event.and (eventually_mem_set.mpr (Ioo_mem_nhdsGT hst))).exists
  refine eq.1.trans_le (le_ciInf fun k => ?_)
  split
  · rename_i hk
    exact le_of_not_ge fun hkr => hk.not_ge ((hm hkr).trans (hr.le.trans hs))
  · exact eq.2.le

lemma arrival_spec (h : regular n) (hi : i < n a t) :
    ring n a (arrival n a t i) ∧ leftLim (n a) (arrival n a t i) = i := by
  let r := arrival n a t i
  have hm := (h a).2.1
  have h₀ : 0 < r := before_arrival h hi (by rw [(h a).1]; exact Nat.zero_le _)
  have h₁ : i < n a r := lt_of_not_ge fun hle => (lt_irrefl r) (before_arrival h hi hle)
  have hnb := nhdsLT_neBot_of_exists_lt ⟨0, h₀⟩
  have h₂ : leftLim (n a) r ≤ i := by
    refine le_of_tendsto (hm.tendsto_leftLim r) ?_
    filter_upwards [self_mem_nhdsWithin] with u hu
    exact le_of_not_gt fun hgt => (not_lt_of_ge (arrival_le hm hgt)) hu
  have hr : ring n a r := ⟨h₀, h₂.trans_lt h₁⟩
  have he := ((h a).2.2.2.2 r hr).1
  exact ⟨hr, h₂.antisymm (by change i ≤ leftLim (n a) r; omega)⟩

lemma arrival_of_ring (h : regular n) (hr : ring n a s) (hst : s ≤ t) :
    leftLim (n a) s < n a t ∧ arrival n a t (leftLim (n a) s) = s := by
  have hm := (h a).2.1
  have hi := hr.2.trans_le (hm hst)
  refine ⟨hi, (arrival_le hm hr.2).antisymm (le_of_not_gt fun hlt => ?_)⟩
  obtain ⟨hr', he⟩ := arrival_spec h hi
  exact hr'.2.not_ge ((hm.le_leftLim hlt).trans he.ge)

/-- Read all marks from the stopped inputs on (s,t]. -/
theorem fires_iff_index (h : regular n) (b : Marks) {u : Time} (hu : u ≤ t) (g : Mark) :
    fires n b a u g ↔ ∃ i < n a t, arrival n a t i = u ∧ b (a,i) = g := by
  constructor
  · rintro ⟨hr, hg⟩
    exact ⟨_, (arrival_of_ring h hr hu).1, (arrival_of_ring h hr hu).2, hg⟩
  · rintro ⟨i, hi, rfl, hg⟩
    obtain ⟨hr, he⟩ := arrival_spec h hi
    exact ⟨hr, by rw [he, hg]⟩

end TetrominoDeposition.Graphical
