/-
Le Chen. T:sh-order, unit 9. Locate the first separation in forward
clock time and identify the unique neighbouring pair of WinMeetPair.
-/
module

public import TetrominoDeposition.Bar.WinnerProofPaths

@[expose] public section
noncomputable section

set_option autoImplicit false

open Set
open scoped NNReal Classical

namespace TetrominoDeposition.Bar
open Graphical Cell

namespace Winner

variable {n : Counts} {t u s : Time} {R : Set Time} {A J : Time → ℤ}

/-- At zero the two positions agree. At the horizon they differ.
Take the least separated cut among the finitely many candidate changes
and the horizon, then compare arbitrary cuts with the last change. -/
lemma separation (fin : R.Finite) (hzero : A 0 = J 0) (ht : A t ≠ J t)
    (step : ∀ a b : Time, a < b → b ≤ t → (∀ v ∈ R, v ∉ Ioo a b) →
      OneStep n R a b A ∧ OneStep n R a b J) :
    ∃ u : Time, 0 < u ∧ u ≤ t ∧ A u ≠ J u ∧ ∀ a < u, A a = J a := by
  let S := {v ∈ insert t R | A v ≠ J v}
  have hf : S.Finite := (fin.insert t).subset fun _ hv => hv.1
  obtain ⟨u, ⟨-, hu⟩, low⟩ := hf.isCompact.exists_isLeast
    ⟨t, mem_insert _ _, ht⟩
  have hut : u ≤ t := low ⟨mem_insert _ _, ht⟩
  have hu0 : 0 < u := lt_of_le_of_ne bot_le (fun e => hu (e ▸ hzero))
  refine ⟨u, hu0, hut, hu, ?_⟩
  intro a ha
  obtain ⟨v, ⟨hv, hva⟩, last⟩ :=
    ((fin.insert 0).inter_of_left (Iic a)).isCompact.exists_isGreatest
      ⟨0, mem_insert _ _, (bot_le : (0 : Time) ≤ a)⟩
  change v ≤ a at hva
  have he : A v = J v := by
    rcases hv with rfl | hv
    · exact hzero
    by_contra h
    exact (hva.trans_lt ha).not_ge (low ⟨mem_insert_of_mem _ hv, h⟩)
  rcases hva.eq_or_lt with rfl | hlt
  · exact he
  have gap (b : Time) (hb : b ∈ R) (hba : b ≤ a) : b ≤ v :=
    last ⟨mem_insert_of_mem _ hb, hba⟩
  have hna : a ∉ R := fun h => hlt.not_ge (gap a h le_rfl)
  obtain ⟨ha', hj'⟩ := step v a hlt (ha.le.trans hut)
    (fun b hb h => h.1.not_ge (gap b hb h.2.le))
  have ea : A v = A a := Classical.byContradiction fun h => hna (ha'.2 h).1
  have ej : J v = J a := Classical.byContradiction fun h => hna (hj'.2 h).1
  exact ea.symm.trans (he.trans ej)

/-- Two distinct columns cannot both ring at the same time. -/
lemma adjacent (hn : good n) (hlt : A u < J u) (he : A s = J s)
    (ha : OneStep n R s u A) (hj : OneStep n R s u J) :
    J u = A u + 1 ∧ (ring n (A u) u ∨ ring n (A u + 1) u) := by
  have da := abs_le.mp ha.1
  have dj := abs_le.mp hj.1
  by_cases ea : A s = A u
  · have ej : J s ≠ J u := by omega
    have hz : J u = A u + 1 := by omega
    exact ⟨hz, .inr (hz ▸ (hj.2 ej).2)⟩
  · have ra := (ha.2 ea).2
    have ej : J s = J u := by
      by_contra h
      have rj := (hj.2 h).2
      exact ra.2.ne (((hn.1 (J u)).2.2.2.2 u rj).2 (A u) hlt.ne).symm
    exact ⟨by omega, .inl ra⟩

/-- A rational interval of agreement immediately below r excludes
any strictly earlier separation, by coalescence at each lower cut. -/
lemma no_later (hu : A u ≠ J u) (hdown : ∀ a b : Time, a ≤ b → b ≤ t → A b = J b → A a = J a)
    {r : Time} (hr : r ≤ t) {e : ℚ} (he : 0 < (e : ℝ))
    (agree : ∀ q : ℚ, (r : ℝ) - (e : ℝ) < (q : ℝ) → 0 < (q : ℝ) → (q : ℝ) < (r : ℝ) →
      A (q : ℝ).toNNReal = J (q : ℝ).toNNReal) : r ≤ u := by
  by_contra! hur
  have hlt : max (u : ℝ) ((r : ℝ) - e) < (r : ℝ) :=
    max_lt (by exact_mod_cast hur) (sub_lt_self _ he)
  obtain ⟨q, hq, hqr⟩ := exists_rat_btwn hlt
  obtain ⟨huq, heq⟩ := max_lt_iff.mp hq
  have hq0 : 0 < (q : ℝ) := u.coe_nonneg.trans_lt huq
  have hqu : u ≤ (q : ℝ).toNNReal := by
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hq0.le]
    exact huq.le
  have hqt : (q : ℝ).toNNReal ≤ t := by
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hq0.le]
    exact hqr.le.trans (NNReal.coe_le_coe.mpr hr)
  exact hu (hdown _ _ hqu hqt (agree q heq hq0 hqr))

end Winner

open Winner

theorem firstMeeting (sel : BarParentSelection) : FirstMeeting := by
  intro n hn t l hleft meet
  let A := posA n edgeMarks t l
  let J := posJ n edgeMarks t l
  obtain ⟨top, order, down⟩ := winnersOrdered sel n hn t l hleft
  obtain ⟨q, hq, hqt, eq⟩ := meet
  have hqt' : (q : ℝ).toNNReal ≤ t := by
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hq.le]
    exact hqt
  have zero : A 0 = J 0 := down 0 _ bot_le hqt' eq
  obtain ⟨R, fin, -, step⟩ := steps sel hn t l
  obtain ⟨u, hu0, hut, hu, before⟩ := separation fin zero top.ne step
  obtain ⟨s, ⟨-, hsu⟩, last⟩ :=
    ((fin.insert 0).inter_of_left (Iio u)).isCompact.exists_isGreatest
      ⟨0, mem_insert _ _, hu0⟩
  change s < u at hsu
  obtain ⟨ha, hj⟩ := step s u hsu hut
    (fun v hv h => h.1.not_ge (last ⟨mem_insert_of_mem _ hv, h.2⟩))
  obtain ⟨hadj, ring⟩ := adjacent hn ((order u hut).lt_of_ne hu) (before s hsu) ha hj
  refine ⟨u, hu0, hut, ⟨rfl, hadj, 1, by norm_num, ?_⟩, ring, ?_⟩
  · intro p _ hp hpu
    apply before
    rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ hp.le]
    exact hpu
  · rintro z r _ hr ⟨har, hjr, e, he, agree⟩
    have hru := no_later hu down hr he agree
    have hur : u ≤ r := by
      by_contra! h
      have hnot : A r ≠ J r := by
        change A r = z at har
        change J r = z + 1 at hjr
        omega
      exact hnot (before r h)
    have h := hru.antisymm hur
    subst r
    exact ⟨rfl, har.symm⟩

end TetrominoDeposition.Bar
