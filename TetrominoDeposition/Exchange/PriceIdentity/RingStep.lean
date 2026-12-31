/-
Le Chen. Continuation update at a ring of mark m and gBot at cut u equals the mark-indexed
after-shift maximum kBotJ.
-/

module
public import TetrominoDeposition.Exchange.PriceIdentity.BridgeMeas
public import TetrominoDeposition.Exchange.PriceIdentity.InsertGen
public import TetrominoDeposition.Exchange.PriceIdentity.RightWindowAtRing
public import TetrominoDeposition.Exchange.PriceIdentity.PvalStep

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology Classical

namespace TetrominoDeposition.Exchange.PriceIdentity

open Graphical Cell PriceTable

/-- Continuation update at a launch of mark `m`: E adds stay and neighbours, S adds stay. -/
def contUp (m : Bool) (a : ℤ) (H0 : ℤ → WithBot ℝ) (y : ℤ) : WithBot ℝ :=
  if m then eHnew a H0 y else stayUp a H0 y

lemma contUp_true (a : ℤ) (H0 : ℤ → WithBot ℝ) (y : ℤ) :
    contUp true a H0 y = eHnew a H0 y := rfl

lemma contUp_false (a : ℤ) (H0 : ℤ → WithBot ℝ) (y : ℤ) :
    contUp false a H0 y = stayUp a H0 y := rfl

lemma contUp_ne {m : Bool} {a y : ℤ} (hy : y ≠ a) (H0 : ℤ → WithBot ℝ) :
    contUp m a H0 y = H0 y := by
  cases m with
  | true => exact eHnew_ne hy H0
  | false => exact stayUp_ne hy H0

/-- After-shift K maximum `gSup (jUp m a P) H0` with `P = shiftArr F lab`. -/
def kBotJ (m : Bool) (a : ℤ) (F H0 : ℤ → WithBot ℝ) (lab : ℤ → Option Bool) :
    WithBot ℝ :=
  gSup (jUp m a (PriceSample.shiftArr F lab)) H0

/-- Before-translation GV maximum: E is gVal's inner sSup, S uses stayUp on F with lab. -/
def gvBot (m : Bool) (a : ℤ) (F H0 : ℤ → WithBot ℝ) (lab : ℤ → Option Bool) :
    WithBot ℝ :=
  if m then gSup (PriceSample.shiftArr (PriceSample.launchArr a F)
      (PriceSample.launchLab a F lab)) H0
    else gSup (PriceSample.shiftArr (stayUp a F) lab) H0

lemma not_ring_of_ne {n : Counts} (hreg : regular n) {a y : ℤ} {u : Time}
    (hra : ring n a u) (hy : y ≠ a) : ¬ ring n y u := by
  intro hr
  have hlast := (hreg a).2.2.2.2 u hra
  have hle : n y u = leftLim (n y) u := hlast.2 y hy
  have h2 := hr.2
  rw [hle] at h2
  exact lt_irrefl _ h2

lemma ring_addRing_self {z : ℤ} {u : Time} {n : Counts} (hn : regular n)
    (hu : 0 < u) : ring (Ages.Insert.addRing z u n) z u := by
  have hleft := Ages.Insert.left_add (z := z) (u := u) (i := z) hn hu
  have hleft' : leftLim (Ages.Insert.addRing z u n z) u = leftLim (n z) u := by
    simpa using hleft
  refine ⟨hu, ?_⟩
  rw [hleft']
  have hval : (Ages.Insert.addRing z u n) z u = n z u + 1 := by
    simp [Ages.Insert.addRing]
  rw [hval]
  have hle : leftLim (n z) u ≤ n z u := (hn z).2.1.leftLim_le (le_refl u)
  omega

lemma readers_sup_weight_E (G : ℤ → WithBot ℝ) :
    (readers (cell true)).sup (fun c =>
      ((weight (cell true) 0 c : ℝ) : WithBot ℝ) + G c) =
      max (G 0 + 1) (max (G (-1)) (G 1)) := by
  have hR : readers (cell true) = ({-1, 0, 1} : Finset ℤ) := by
    simpa using (cell_data true).2.1
  have hw0 : weight (cell true) 0 0 = 1 := by decide
  have hw1 : weight (cell true) 0 1 = 0 := by decide
  have hw_1 : weight (cell true) 0 (-1) = 0 := by decide
  rw [hR]
  simp only [Finset.sup_insert, Finset.sup_singleton, hw0, hw1, hw_1]
  norm_num
  ac_rfl

lemma readers_sup_weight_S (G : ℤ → WithBot ℝ) :
    (readers (cell false)).sup (fun c =>
      ((weight (cell false) 0 c : ℝ) : WithBot ℝ) + G c) = G 0 + 1 := by
  have hR : readers (cell false) = ({0} : Finset ℤ) := by
    simpa using (cell_data false).2.1
  have hw0 : weight (cell false) 0 0 = 1 := by decide
  rw [hR]
  simp only [Finset.sup_singleton, hw0]
  norm_num
  exact add_comm _ _

lemma hMax_at_ring_eq_contUp {n : Counts} {b : Bits} (hn : good n)
    {u : Time} (hu0 : (0 : Time) < u) {a : ℤ} {m : Bool} (hra : ring n a u)
    (hmark : b (a, leftLim (n a) u) = m) (y : ℤ) :
    PriceSample.hMax n b u y =
      contUp m a (PassBefore.hMaxB n b u) y := by
  classical
  by_cases hya : y = a
  · subst y
    set F : Finset ℤ := {a - 1, a, a + 1} with hFdef
    obtain ⟨s₀, hs₀u, havoid⟩ := exists_low_avoiding_finset hn.1 hu0 F
    have hsa0 : max s₀ (0 : Time) < u := max_lt hs₀u hu0
    obtain ⟨s, hs0, hsu⟩ := exists_between hsa0
    have hs₀s : s₀ < s := lt_of_le_of_lt (le_max_left _ _) hs0
    have h0s : (0 : Time) < s := lt_of_le_of_lt (le_max_right _ _) hs0
    have hFc : ∀ c ∈ readers (cell (b (a, leftLim (n a) u))), a + c ∈ F := by
      intro c hc
      rw [hmark] at hc
      have hrc := (cell_data m).2.1
      cases m with
      | true =>
        simp only [reduceIte] at hrc
        rw [hrc] at hc
        simp only [hFdef, Finset.mem_insert, Finset.mem_singleton] at hc ⊢
        omega
      | false =>
        simp only [Bool.false_eq_true, reduceIte] at hrc
        rw [hrc] at hc
        simp only [Finset.mem_singleton] at hc
        subst c
        simp [hFdef]
    have hquietF : ∀ v, s < v → v < u → ∀ a' ∈ F, ¬ ring n a' v := by
      intro v hv0 hv1 a' ha'
      exact havoid v (lt_trans hs₀s hv0) hv1 a' ha'
    have hbase := hMax_at_ring_eq hn hu0 hra hsu h0s hFc hquietF
    rw [hmark] at hbase
    have hH0 (z : ℤ) (hzF : z ∈ F) : PassBefore.hMaxB n b u z = PriceSample.hMax n b s z := by
      apply PassBefore.hMaxB_eq_hMax_of_quiet hn hsu z
      intro v hv0 hvu
      exact havoid v (lt_trans hs₀s hv0) hvu z hzF
    have hzF1 : a - 1 ∈ F := by simp [hFdef]
    have hzF2 : a ∈ F := by simp [hFdef]
    have hzF3 : a + 1 ∈ F := by simp [hFdef]
    cases m with
    | true =>
      have hbase' := hbase.trans (readers_sup_weight_E (fun c => PriceSample.hMax n b s (a + c)))
      simp only [contUp_true, eHnew_at]
      rw [hbase']
      rw [hH0 a hzF2, hH0 (a - 1) hzF1, hH0 (a + 1) hzF3]
      simp [sub_eq_add_neg]
    | false =>
      have hbase' := hbase.trans (readers_sup_weight_S (fun c => PriceSample.hMax n b s (a + c)))
      simp only [contUp_false, stayUp_at]
      rw [hbase', hH0 a hzF2]
      simp
  · have hnr : ¬ ring n y u := not_ring_of_ne hn.1 hra hya
    set F : Finset ℤ := {a, y} with hFdef
    obtain ⟨s₀, hs₀u, havoid⟩ := exists_low_avoiding_finset hn.1 hu0 F
    have hsa0 : max s₀ (0 : Time) < u := max_lt hs₀u hu0
    obtain ⟨s, hs0, hsu⟩ := exists_between hsa0
    have hs₀s : s₀ < s := lt_of_le_of_lt (le_max_left _ _) hs0
    have hnoS : ∀ v : Time, s < v → v < u → ¬ ring n y v := by
      intro v hv0 hvu
      exact havoid v (lt_trans hs₀s hv0) hvu y (by simp [hFdef])
    have hnoS' : ∀ v : Time, s < v → v ≤ u → ¬ ring n y v := by
      intro v hv0 hvu
      by_cases hv_eq : v = u
      · subst v; exact hnr
      · exact hnoS v hv0 (lt_of_le_of_ne hvu hv_eq)
    have h1 : PassBefore.hMaxB n b u y = PriceSample.hMax n b s y :=
      PassBefore.hMaxB_eq_hMax_of_quiet hn hsu y hnoS
    have h2 : PriceSample.hMax n b s y = PriceSample.hMax n b u y :=
      hMax_eq_of_quiet_right (le_of_lt hsu) hnoS'
    rw [contUp_ne hya]
    exact h2.symm.trans h1.symm

lemma sSup_contUp_transpose {m : Bool} {a : ℤ} {P H0 : ℤ → WithBot ℝ}
    (hPfin : {z : ℤ | P z ≠ ⊥}.Finite) :
    sSup (Set.range (fun y => P y + contUp m a H0 y)) =
      gSup (jUp m a P) H0 := by
  cases m with
  | true =>
    have hP : BddAbove (Set.range (fun y => P y + contUp true a H0 y)) := by
      apply Finite.bddAbove
      apply range_add_left_finite
      exact hPfin
    have hL : BddAbove (Set.range (fun y => PriceSample.launchArr a P y + H0 y)) := by
      apply Finite.bddAbove
      exact range_add_left_finite H0 (launchArr_support_finite hPfin a)
    simp only [contUp_true, jUp_true, gSup]
    exact sSup_eHnew_transpose a hP hL
  | false =>
    simp only [contUp_false, jUp_false, gSup]
    exact sSup_stayUp_transpose a

lemma gBot_eq_kBotJ_of_ring {n : Counts} {b : Bits} (hn : good n)
    {u hor : Time} (hu0 : (0 : Time) < u) {a : ℤ} {m : Bool}
    (hra : ring n a u) (hmark : b (a, leftLim (n a) u) = m)
    (l : Ordered.Offers) (bp : ℝ) :
    gBot n b u hor l bp =
      kBotJ m a (PriceSample.fArr n b u hor l bp) (PassBefore.hMaxB n b u)
        (PriceSample.labAt n b u hor l bp) := by
  have hH : PriceSample.hMax n b u = contUp m a (PassBefore.hMaxB n b u) := by
    funext y
    exact hMax_at_ring_eq_contUp hn hu0 hra hmark y
  have hPfin : {z : ℤ | PArr n b u hor l bp z ≠ ⊥}.Finite :=
    pArr_support_finite hn u hor l bp
  have htr := sSup_contUp_transpose (m := m) (a := a)
    (P := PArr n b u hor l bp) (H0 := PassBefore.hMaxB n b u) hPfin
  change sSup (Set.range (fun y => PArr n b u hor l bp y + PriceSample.hMax n b u y)) =
      sSup (Set.range (fun y => jUp m a (PArr n b u hor l bp) y + PassBefore.hMaxB n b u y))
  rw [hH]
  exact htr

end TetrominoDeposition.Exchange.PriceIdentity
