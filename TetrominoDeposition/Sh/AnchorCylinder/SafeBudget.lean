/- Le Chen. Square V.3. Book, Chapter 20. -/
module

public import TetrominoDeposition.Sh.AnchorCylinder.PieceCost
public import TetrominoDeposition.Sh.AnchorCylinder.ExitGrid

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Filter Function
open scoped Classical ENNReal NNReal

namespace TetrominoDeposition.Sh.AnchorCylinder
open Graphical Shells Anchor Exchange Cuts Refill AnchorTestCount
open Shells.Variables (Scales)
universe u

namespace Exit
open LocalPrice

variable {Q : Box} {k : ℕ} {i : Fin k} {v h d w δ : ℝ} {n : Counts}

lemma check_of_cost (hn : good n)
    (hx : NoExit Q n (entrance Q k i) (exitFace Q k i))
    (hw : (Q.D-1)*Q.W ≤ w)
    (he : ¬ Expensive n (start Q k i) (step Q k) v h d (siteWindow Q.b.2 w)) :
    n ∈ check Q k i v h d := by
  apply (check_iff hn).mpr
  intro p hp hs hf
  refine ⟨hx _ hp hs hf,?_⟩
  intro hc
  by_contra hh
  apply he
  refine ⟨p,le_trans hs hw,le_trans hf hw,?_,hc⟩
  rw [last_eq] at hp hh
  exact ⟨hp,fun q hq hq₁ hq₂ => not_lt.mp fun ht => hh ⟨q,hq,hq₁,hq₂,ht⟩⟩

lemma bad_bound {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N : Ω → Counts} (hn : Clocks P N) (hk : 0 < k)
    (hw : (Q.D-1)*Q.W ≤ w)
    (hx : P.real {x | ∃ i : Fin k, ¬ NoExit Q (N x) (entrance Q k i) (exitFace Q k i)} ≤ δ)
    (he : ∀ i : Fin k, P.real {x | Expensive (N x) (start Q k i) (step Q k) v h d
      (siteWindow Q.b.2 w)} ≤ δ/k) :
    P.real {x | N x ∈ bad Q k v h d} ≤ δ+δ := by
  let X := {x | ∃ i : Fin k, ¬ NoExit Q (N x) (entrance Q k i) (exitFace Q k i)}
  let E := fun i : Fin k => {x | Expensive (N x) (start Q k i) (step Q k) v h d
      (siteWindow Q.b.2 w)}
  have ht : P.real (⋃ i, E i) ≤ δ := by
    refine (measureReal_iUnion_fintype_le E).trans ((Finset.sum_le_sum fun i _ => he i).trans_eq ?_)
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_div_cancel₀ _
      (by positivity : (k:ℝ) ≠ 0)]
  refine le_trans ?_ ((measureReal_union_le X (⋃ i, E i)).trans (add_le_add hx ht))
  apply ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [(depth_and_good hn).2] with x hg
  intro hb
  obtain ⟨j,hj⟩ := mem_iUnion.mp hb
  by_cases hne : NoExit Q (N x) (entrance Q k j) (exitFace Q k j)
  · exact .inr (mem_iUnion.mpr ⟨j,by_contra fun h₀ => hj (check_of_cost hg hne hw h₀)⟩)
  exact .inl ⟨j,hne⟩

variable {S : Scales} {g : ℝ → ℝ} {D τ : ℝ}

theorem safe_budget (hc : AnchorSlabCosts.{u}) (hv : Cuts.Speed.{u} g) (hs : S.Physical g)
    (hd : 30 ≤ D) (hτ : 0 < τ) :
    ∃ k : ℕ, 2400 < k ∧ ∃ M : ℝ, 1 ≤ M ∧
      ∀ᶠ r : ℝ in atTop, ∀ (d : Data) (z : Cut), Active d r z →
      let Q := AnchorTestCount.box d S D r z
      let l := step Q k
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (N : Ω → Counts), Clocks P N →
          P {x | N x ∈ bad Q k (g 0) (S.B (l/M)) (M*S.B l)} ≤ ENNReal.ofReal (τ/2) := by
  obtain ⟨m,hm,hm'⟩ := ((grid hc hv hs (show 1 < D by linarith)
    (show 0 < τ/4 by positivity)).and (eventually_gt_atTop 200)).exists
  let k := 12*m
  have hk : 2400 < k := by unfold k; omega
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
  obtain ⟨M,hM,hcost⟩ := cost_tail hc hv hs (one_le_mul_of_one_le_of_one_le
    (show 1 ≤ D-1 by linarith) hk') (show 0 < τ/4/k by positivity)
  have ht : Tendsto (fun r : ℝ => 12*r/k) atTop atTop :=
    (tendsto_id.const_mul_atTop (by norm_num : (0:ℝ) < 12)).atTop_div_const (by positivity)
  refine ⟨k,hk,M,hM,?_⟩
  filter_upwards [hm,ht.eventually hcost,ht.eventually_ge_atTop S.t₀,eventually_gt_atTop 0]
    with r hr hu hl hr'
  intro d z hz Q l Ω _ P _ N hN
  have hwidth : (Q.D-1)*Q.W ≤ (D-1)*k*S.W l := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (piece_scale (M := 1) hs hk hr' hl).2.1 (by change 0 ≤ D-1; linarith)
  rw [← ofReal_measureReal (μ := P)]
  apply ENNReal.ofReal_le_ofReal
  refine (bad_bound hN (by omega : 0 < k) hwidth (hr d z hz Ω P N hN) ?_).trans (by linarith)
  intro i
  exact hu _ (substrip (Q := Q) hr' hz hk i).2.2.2.1 z.2 Ω P N hN

end Exit

end TetrominoDeposition.Sh.AnchorCylinder
