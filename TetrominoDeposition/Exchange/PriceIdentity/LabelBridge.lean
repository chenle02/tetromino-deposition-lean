/-
Le Chen. Label order on allowed lists, hMaxB = hMax away from ring times,
and the bridge from gLeftBot to gvBot off the finite tie set.
-/

module
public import TetrominoDeposition.Exchange.PriceIdentity.ArrSum
public import TetrominoDeposition.Exchange.PriceIdentity.WinExchange
public import TetrominoDeposition.Exchange.PriceIdentity.BelowStep
public import TetrominoDeposition.Exchange.PriceIdentity.GBotMeas
public import TetrominoDeposition.Exchange.PriceIdentity.RightWindowAtRing

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology Classical

namespace TetrominoDeposition.Exchange.PriceIdentity

open Graphical Cell PriceTable

/-- Strict preferences for class A are on the left of those for j. -/
lemma labOrd_labAt {n : Counts} {b : Bits} {r hor : Time} (hn : good n) (hrh : r ≤ hor)
    {l : Ordered.Offers} (hlj : ∀ k : Fin l.size, l.site k < l.j) (bp : ℝ) :
    LabelOrd (labOf (PriceSample.dA n b r hor l) (PriceSample.dJ n b r hor l) bp) := by
  classical
  intro x₁ x₂ h12 hf hx2t
  have hf' : max (PriceSample.dA n b r hor l x₁)
        (PriceSample.dJ n b r hor l x₁ + (bp : WithBot ℝ)) ≠ ⊥ ∧
      PriceSample.dA n b r hor l x₁ < PriceSample.dJ n b r hor l x₁ + (bp : WithBot ℝ) :=
    labVal_false_iff.mp hf
  have ht' := (BelowMeas.labVal_true_iff _ _ _).mp hx2t
  have hle₂ : PriceSample.dJ n b r hor l x₂ + (bp : WithBot ℝ) ≤
      PriceSample.dA n b r hor l x₂ := le_of_not_gt ht'.2
  have hdJ1 : PriceSample.dJ n b r hor l x₁ ≠ ⊥ := by
    intro h
    have h2 := hf'.2
    rw [h] at h2
    simp at h2
  have hdA2 : PriceSample.dA n b r hor l x₂ ≠ ⊥ := by
    intro hb
    by_cases hj : PriceSample.dJ n b r hor l x₂ + (bp : WithBot ℝ) = ⊥
    · exact ht'.1 ((wb_max_eq_bot_iff _ _).mpr ⟨hb, hj⟩)
    · have hlt : PriceSample.dA n b r hor l x₂ <
          PriceSample.dJ n b r hor l x₂ + (bp : WithBot ℝ) := by
        rw [hb]
        exact lt_of_le_of_ne bot_le (Ne.symm hj)
      exact ht'.2 hlt
  have hUniv : (Finset.univ : Finset (Fin l.size)).Nonempty :=
    ⟨⟨0, l.nonempty⟩, Finset.mem_univ _⟩
  obtain ⟨k0, _, hk0⟩ := Finset.exists_mem_eq_sup
    (Finset.univ : Finset (Fin l.size)) hUniv
    (fun k : Fin l.size => ((l.offer k : ℝ) : WithBot ℝ) +
      PriceSample.pval n b r hor x₂ (l.site k))
  have hdA2eq : PriceSample.dA n b r hor l x₂ =
      ((l.offer k0 : ℝ) : WithBot ℝ) + PriceSample.pval n b r hor x₂ (l.site k0) := hk0
  have hpvalA : PriceSample.pval n b r hor x₂ (l.site k0) ≠ ⊥ := by
    rw [hdA2eq] at hdA2
    intro hp
    apply hdA2
    rw [hp]
    simp
  have hpJ_ne : passage n (marks b) r hor x₁ l.j ≠ ⊥ :=
    mt (WbMeas.pval_bot_iff _ _ _ _ _ _).mpr hdJ1
  have hpA_ne : passage n (marks b) r hor x₂ (l.site k0) ≠ ⊥ :=
    mt (WbMeas.pval_bot_iff _ _ _ _ _ _).mpr hpvalA
  obtain ⟨p, hp_eq, -⟩ := optimal_weight hn hrh hpA_ne
  obtain ⟨q, hq_eq, -⟩ := optimal_weight hn hrh hpJ_ne
  obtain ⟨k, m, hk', hm', hsum⟩ :=
    passage_exchange_int hn hrh (hlj k0) h12 hp_eq hq_eq
  have hJ1q : PriceSample.dJ n b r hor l x₁ = ((q : ℝ) : WithBot ℝ) :=
    WbMeas.pval_of_passage_eq hq_eq
  have hJ2m : PriceSample.dJ n b r hor l x₂ = ((m : ℝ) : WithBot ℝ) :=
    WbMeas.pval_of_passage_eq hm'
  have hpK : PriceSample.pval n b r hor x₁ (l.site k0) = ((k : ℝ) : WithBot ℝ) :=
    WbMeas.pval_of_passage_eq hk'
  have hpP : PriceSample.pval n b r hor x₂ (l.site k0) = ((p : ℝ) : WithBot ℝ) :=
    WbMeas.pval_of_passage_eq hp_eq
  have hle_sup : ((l.offer k0 : ℝ) : WithBot ℝ) +
      PriceSample.pval n b r hor x₁ (l.site k0) ≤ PriceSample.dA n b r hor l x₁ :=
    Finset.le_sup (s := Finset.univ)
      (f := fun k : Fin l.size => ((l.offer k : ℝ) : WithBot ℝ) +
        PriceSample.pval n b r hor x₁ (l.site k)) (Finset.mem_univ k0)
  rw [hpK] at hle_sup
  have h1wb := lt_of_le_of_lt hle_sup hf'.2
  rw [hJ1q] at h1wb
  rw [hJ2m, hdA2eq, hpP] at hle₂
  have hr1 : (l.offer k0 : ℝ) + (k : ℝ) < (q : ℝ) + bp := by
    rw [← WithBot.coe_add, ← WithBot.coe_add] at h1wb
    exact_mod_cast h1wb
  have hr2 : (m : ℝ) + bp ≤ (l.offer k0 : ℝ) + (p : ℝ) := by
    rw [← WithBot.coe_add, ← WithBot.coe_add] at hle₂
    exact_mod_cast hle₂
  have hr3 : (p : ℝ) + (q : ℝ) ≤ (k : ℝ) + (m : ℝ) := by exact_mod_cast hsum
  linarith

/-- Away from original ring times at cut u, the left-limit max equals hMax at u. -/
lemma hMaxB_eq_hMax_of_no_ring {n : Counts} {b : Bits} {u : Time}
    (hn : good n) (hu0 : (0 : Time) < u) (hq : ∀ y : ℤ, ¬ ring n y u) (y : ℤ) :
    PassBefore.hMaxB n b u y = PriceSample.hMax n b u y := by
  obtain ⟨s₀, hs₀u, havoid⟩ := exists_low_avoiding_finset hn.1 hu0 {y}
  have hno1 : ∀ v : Time, s₀ < v → v < u → ¬ ring n y v :=
    fun v hv0 hvu => havoid v hv0 hvu y (Finset.mem_singleton_self y)
  have hno2 : ∀ v : Time, s₀ < v → v ≤ u → ¬ ring n y v := by
    intro v hv0 hvu
    rcases lt_or_eq_of_le hvu with hv | hv
    · exact hno1 v hv0 hv
    · subst v
      exact hq y
  exact (PassBefore.hMaxB_eq_hMax_of_quiet hn hs₀u y hno1).trans
    (hMax_eq_of_quiet_right (le_of_lt hs₀u) hno2)

/-- Left-limit shifted maximum at a ring of mark m equals gvBot at the cut arrays. -/
lemma gLeftBot_eq_gvBot {n : Counts} {b : Bits} {u hor : Time} (hn : good n)
    (_hu0 : (0 : Time) < u) (huh : u ≤ hor) {a : ℤ} {m : Bool}
    (hmark : b (a, leftLim (n a) u) = m) (l : Ordered.Offers) (bp : ℝ)
    (hbp : bp ∉ tieSetU (PriceSample.dA n b u hor l) (PriceSample.dJ n b u hor l) a
      (belowBox n hor l a)) :
    BelowMeas.gLeftBot n b u a hor l bp =
      gvBot m a (PriceSample.fArr n b u hor l bp) (PassBefore.hMaxB n b u)
        (PriceSample.labAt n b u hor l bp) := by
  classical
  have hfAb : fAb n b u a hor l bp = jUp m a (PriceSample.fArr n b u hor l bp) :=
    funext (fAb_eq_jUp_fArr hmark bp)
  have hlab_all : ∀ z ∈ belowBox n hor l a, labAb n b u a hor l bp z =
      gvLab m a (PriceSample.fArr n b u hor l bp) (PriceSample.labAt n b u hor l bp) z := by
    intro z hzL
    cases m with
    | false => exact labAb_eq_labAt_of_false hmark bp z
    | true =>
      have hAb : labAb n b u a hor l bp z =
          labVal (PriceSample.launchArr a (PriceSample.dA n b u hor l) z)
            (PriceSample.launchArr a (PriceSample.dJ n b u hor l) z) bp := by
        unfold labAb
        rw [dAb_eq_jUp hmark z, dJb_eq_jUp hmark z]
        simp only [jUp_true]
      rw [hAb]
      have hnt := noTie4_of_not_mem_tieSetU hbp hzL
      have hlaunch := launchLabel_eq_of_noTie4
        (PriceSample.dA n b u hor l) (PriceSample.dJ n b u hor l) a z bp hnt
      have hFfun : (fun w => max (PriceSample.dA n b u hor l w)
          (PriceSample.dJ n b u hor l w + (bp : WithBot ℝ))) =
          PriceSample.fArr n b u hor l bp := rfl
      have hLfun : (fun w => labVal (PriceSample.dA n b u hor l w)
          (PriceSample.dJ n b u hor l w) bp) =
          PriceSample.labAt n b u hor l bp := by
        funext w; exact (labAt_eq_labVal n b u hor l bp w).symm
      rw [hFfun, hLfun] at hlaunch
      simpa only [gvLab, reduceIte] using hlaunch
  have hJsup : {z : ℤ | jUp m a (PriceSample.fArr n b u hor l bp) z ≠ ⊥}.Finite :=
    jUp_support_finite (PriceTable.fArr_support_finite_all (b := b) hn u hor l bp) m a
  rw [gvBot_eq]
  unfold BelowMeas.gLeftBot
  rw [hfAb]
  apply gSup_eq_of_finset (belowX n hor l a)
  · exact range_add_left_finite _ (shiftArr_support_finite hJsup _)
  · exact range_add_left_finite _ (shiftArr_support_finite hJsup _)
  · intro y hy
    apply shiftArr_fArr_eq_bot_of_not_mem
    · exact jUp_eq_bot_of_not_mem_belowS hn huh (mem_belowS_of_not_mem_belowX hy)
    · exact jUp_eq_bot_of_not_mem_belowS hn huh
        (succ_not_mem_belowS_of_not_mem_belowX hy)
  · intro y hy
    apply shiftArr_fArr_eq_bot_of_not_mem
    · exact jUp_eq_bot_of_not_mem_belowS hn huh (mem_belowS_of_not_mem_belowX hy)
    · exact jUp_eq_bot_of_not_mem_belowS hn huh
        (succ_not_mem_belowS_of_not_mem_belowX hy)
  · intro y hy
    exact shiftArr_congr_at rfl rfl (hlab_all y (mem_belowL_of_mem_belowX hy))
      (hlab_all (y + 1) (succ_mem_belowL_of_mem_belowX hy))
  · intro y _
    rfl

end TetrominoDeposition.Exchange.PriceIdentity
