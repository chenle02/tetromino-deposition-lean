/-
Le Chen. WbMeas models for bridgeAt and below-ring arrays, labels and gLeftBot
on measurable sets of good clocks with positive moving real cut.
-/

module
public import TetrominoDeposition.Exchange.PriceIdentity.StayBelow
public import TetrominoDeposition.Exchange.PriceTable.PriceIntMeas
public import TetrominoDeposition.Exchange.PriceTable.JointGVal
public import TetrominoDeposition.Exchange.PriceTable.WbMeasExt

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology Classical

namespace TetrominoDeposition.Exchange.PriceIdentity

open Graphical Cell PriceTable

namespace BelowMeas

variable {Ω : Type*} [MeasurableSpace Ω] {N : Ω → Counts} {B : Ω → Bits}
    {S : Set Ω}

def wbConstMeas (c : WithBot ℝ) : WbMeas S (fun _ : Ω => c) := by
  cases c with
  | bot => exact WbMeas.botW
  | coe r => exact WbMeas.constW r

def ofSub {T U : Set Ω} {F : Ω → WithBot ℝ} (w : WbMeas T F) (hUT : U ⊆ T) :
    WbMeas U F where
  botS := w.botS
  valR := w.valR
  bot_meas := w.bot_meas
  val_meas := w.val_meas
  bot_iff := fun ω hω => w.bot_iff ω (hUT hω)
  val_eq := fun ω hω => w.val_eq ω (hUT hω)

def brEConst (a w : ℤ) : WithBot ℝ :=
  if w = a then ((1 : ℝ) : WithBot ℝ)
  else if w = a - 1 ∨ w = a + 1 then ((0 : ℝ) : WithBot ℝ) else ⊥

def brSConst (a w : ℤ) : WithBot ℝ :=
  if w = a then ((1 : ℝ) : WithBot ℝ) else ⊥

lemma bridgeAt_by_bit (n : Counts) (b : Bits) (u : Time) (a w : ℤ) :
    bridgeAt n b u a w =
      if b (a, leftLim (n a) u) = true then
        (if w = a then ((1 : ℝ) : WithBot ℝ)
          else if w = a - 1 ∨ w = a + 1 then ((0 : ℝ) : WithBot ℝ) else ⊥)
      else (if w = a then ((1 : ℝ) : WithBot ℝ) else ⊥) := by
  cases hm : b (a, leftLim (n a) u) with
  | true => rw [bridgeAt_E_of_mark hm]; simp
  | false => rw [bridgeAt_S_of_mark hm]; simp

lemma bridgeBit_measSet (hN : Measurable N) (hB : Measurable B) (hS : MeasurableSet S)
    (hg : ∀ ω ∈ S, good (N ω)) {rfun : Ω → ℝ} (hrfun : Measurable rfun) (a : ℤ) :
    MeasurableSet {ω | ω ∈ S ∧ B ω (a, leftLim (N ω a) (rfun ω).toNNReal) = true} := by
  have he : {ω | ω ∈ S ∧ B ω (a, leftLim (N ω a) (rfun ω).toNNReal) = true} =
      {ω | ω ∈ S ∧ ∃ k : ℕ, openCount (N ω a) (rfun ω).toNNReal = k ∧ B ω (a, k) = true} := by
    ext ω
    by_cases hω : ω ∈ S
    · simp only [Set.mem_ofPred_eq, hω, true_and]
      have hgn := hg ω hω
      have hopen := open_read (hgn.1 a).1 (hgn.1 a).2.1 (rfun ω).toNNReal
      rw [← hopen]
      constructor
      · intro hb; exact ⟨_, rfl, hb⟩
      · rintro ⟨k, hk, hb⟩; rw [hk]; exact hb
    · simp [hω]
  rw [he]
  have hlv : Measurable fun ω => openCount (N ω a) (rfun ω).toNNReal :=
    DoubleRing.left_value hN hrfun a
  have hex : MeasurableSet {ω : Ω |
      ∃ k : ℕ, openCount (N ω a) (rfun ω).toNNReal = k ∧ B ω (a, k) = true} := by
    have heq : {ω : Ω |
        ∃ k : ℕ, openCount (N ω a) (rfun ω).toNNReal = k ∧ B ω (a, k) = true} =
        ⋃ k : ℕ, {ω : Ω | openCount (N ω a) (rfun ω).toNNReal = k} ∩
          {ω : Ω | B ω (a, k) = true} := by
      ext ω; simp
    rw [heq]
    apply MeasurableSet.iUnion
    intro k
    have h1 : MeasurableSet {ω : Ω | openCount (N ω a) (rfun ω).toNNReal = k} :=
      hlv (measurableSet_singleton k)
    have h2 : MeasurableSet {ω : Ω | B ω (a, k) = true} :=
      ((measurable_pi_apply (a, k)).comp hB) (measurableSet_singleton true)
    exact h1.inter h2
  exact hS.inter hex

def bridgeAtW (hN : Measurable N) (hB : Measurable B) (hS : MeasurableSet S)
    (hg : ∀ ω ∈ S, good (N ω)) {rfun : Ω → ℝ} (hrfun : Measurable rfun)
    (a w : ℤ) :
    WbMeas S (fun ω => bridgeAt (N ω) (B ω) (rfun ω).toNNReal a w) := by
  let C : Set Ω := {ω | B ω (a, leftLim (N ω a) (rfun ω).toNNReal) = true}
  have hCS : MeasurableSet (C ∩ S) := by
    have h1 := bridgeBit_measSet hN hB hS hg hrfun a
    have he : C ∩ S = {ω | ω ∈ S ∧ B ω (a, leftLim (N ω a) (rfun ω).toNNReal) = true} := by
      ext ω; simp [C, and_comm]
    rw [he]; exact h1
  have hE : WbMeas S (fun _ : Ω => brEConst a w) := wbConstMeas _
  have hS' : WbMeas S (fun _ : Ω => brSConst a w) := wbConstMeas _
  apply WbMeas.congr (WbMeas.iteW hCS hS hE hS')
  intro ω hω
  by_cases hc : ω ∈ C
  · have hm : B ω (a, leftLim (N ω a) (rfun ω).toNNReal) = true := hc
    rw [ite_eq_left hc, bridgeAt_by_bit, ite_eq_left hm]
    rfl
  · have hm : B ω (a, leftLim (N ω a) (rfun ω).toNNReal) ≠ true := fun h => hc h
    rw [ite_eq_right hc, bridgeAt_by_bit, ite_eq_right hm]
    rfl

def dAbW (hN : Measurable N) (hB : Measurable B) {rfun : Ω → ℝ} (hrfun : Measurable rfun)
    (hor : Time) (horReal : ℝ) (hhor : (hor : ℝ) = horReal) (hhr0 : 0 ≤ horReal)
    (l : Ordered.Offers) (a y : ℤ) (hS : MeasurableSet S)
    (hg : ∀ ω ∈ S, good (N ω)) :
    WbMeas S (fun ω => dAb (N ω) (B ω) (rfun ω).toNNReal a hor l y) := by
  apply WbMeas.congr (WbMeas.maxW (dAJ hN hB hrfun hor horReal hhor hhr0 l y hS hg)
    (WbMeas.addW (bridgeAtW hN hB hS hg hrfun a y) (dAJ hN hB hrfun hor horReal hhor hhr0 l a hS hg)))
  intro ω _
  rfl

def dJbW (hN : Measurable N) (hB : Measurable B) {rfun : Ω → ℝ} (hrfun : Measurable rfun)
    (hor : Time) (horReal : ℝ) (hhor : (hor : ℝ) = horReal) (hhr0 : 0 ≤ horReal)
    (l : Ordered.Offers) (a y : ℤ) (hS : MeasurableSet S)
    (hg : ∀ ω ∈ S, good (N ω)) :
    WbMeas S (fun ω => dJb (N ω) (B ω) (rfun ω).toNNReal a hor l y) := by
  apply WbMeas.congr (WbMeas.maxW (dJJ hN hB hrfun hor horReal hhor hhr0 l y hS hg)
    (WbMeas.addW (bridgeAtW hN hB hS hg hrfun a y) (dJJ hN hB hrfun hor horReal hhor hhr0 l a hS hg)))
  intro ω _
  rfl

def fAbW (hN : Measurable N) (hB : Measurable B) {rfun : Ω → ℝ} (hrfun : Measurable rfun)
    (hor : Time) (horReal : ℝ) (hhor : (hor : ℝ) = horReal) (hhr0 : 0 ≤ horReal)
    (l : Ordered.Offers) (a : ℤ) (bp : ℝ) (y : ℤ) (hS : MeasurableSet S)
    (hg : ∀ ω ∈ S, good (N ω)) :
    WbMeas S (fun ω => fAb (N ω) (B ω) (rfun ω).toNNReal a hor l bp y) := by
  apply WbMeas.congr (WbMeas.maxW (dAbW hN hB hrfun hor horReal hhor hhr0 l a y hS hg)
    (WbMeas.addW (dJbW hN hB hrfun hor horReal hhor hhr0 l a y hS hg) (WbMeas.constW bp)))
  intro ω _
  rfl

lemma labVal_true_iff (x j : WithBot ℝ) (bp : ℝ) :
    labVal x j bp = some true ↔
      max x (j + (bp : WithBot ℝ)) ≠ ⊥ ∧ ¬ (x < j + (bp : WithBot ℝ)) := by
  unfold labVal
  by_cases h1 : max x (j + (bp : WithBot ℝ)) = ⊥ <;>
    by_cases h2 : x < j + (bp : WithBot ℝ) <;> simp [h1, h2]

lemma labVal_meas_sets (hS : MeasurableSet S) {Xf Jf : Ω → WithBot ℝ}
    (hx : WbMeas S Xf) (hj : WbMeas S Jf) (bp : ℝ) :
    MeasurableSet {ω | ω ∈ S ∧ labVal (Xf ω) (Jf ω) bp = none} ∧
    MeasurableSet {ω | ω ∈ S ∧ labVal (Xf ω) (Jf ω) bp = some false} ∧
    MeasurableSet {ω | ω ∈ S ∧ labVal (Xf ω) (Jf ω) bp = some true} := by
  have hxj : WbMeas S (fun ω => Jf ω + (bp : WithBot ℝ)) :=
    WbMeas.addW hj (WbMeas.constW bp)
  have hM : WbMeas S (fun ω => max (Xf ω) (Jf ω + (bp : WithBot ℝ))) :=
    WbMeas.maxW hx hxj
  have hne := WbMeas.neBotMeas hS hM
  have hlt := WbMeas.ltMeas hS hx hxj
  have hn : MeasurableSet {ω | ω ∈ S ∧ labVal (Xf ω) (Jf ω) bp = none} := by
    have he : {ω | ω ∈ S ∧ labVal (Xf ω) (Jf ω) bp = none} =
        S \ {ω | ω ∈ S ∧ max (Xf ω) (Jf ω + (bp : WithBot ℝ)) ≠ ⊥} := by
      ext ω; by_cases hω : ω ∈ S <;> simp [hω, labVal_none_iff]
    rw [he]
    exact hS.diff hne
  have hf : MeasurableSet {ω | ω ∈ S ∧ labVal (Xf ω) (Jf ω) bp = some false} := by
    have he : {ω | ω ∈ S ∧ labVal (Xf ω) (Jf ω) bp = some false} =
        {ω | ω ∈ S ∧ max (Xf ω) (Jf ω + (bp : WithBot ℝ)) ≠ ⊥} ∩
          {ω | ω ∈ S ∧ Xf ω < Jf ω + (bp : WithBot ℝ)} := by
      ext ω; by_cases hω : ω ∈ S <;> simp [hω, labVal_false_iff]
    rw [he]
    exact hne.inter hlt
  refine ⟨hn, hf, ?_⟩
  have he : {ω | ω ∈ S ∧ labVal (Xf ω) (Jf ω) bp = some true} =
      S \ ({ω | ω ∈ S ∧ labVal (Xf ω) (Jf ω) bp = none} ∪
        {ω | ω ∈ S ∧ labVal (Xf ω) (Jf ω) bp = some false}) := by
    ext ω
    by_cases hω : ω ∈ S
    · cases h : labVal (Xf ω) (Jf ω) bp with
      | none => simp [h, hω]
      | some b => cases b <;> simp [h, hω]
    · simp [hω]
  rw [he]
  exact hS.diff (hn.union hf)

lemma labAb_meas_sets (hN : Measurable N) (hB : Measurable B) {rfun : Ω → ℝ}
    (hrfun : Measurable rfun) (hor : Time) (horReal : ℝ) (hhor : (hor : ℝ) = horReal)
    (hhr0 : 0 ≤ horReal) (l : Ordered.Offers) (a : ℤ) (bp : ℝ) (z : ℤ)
    (hS : MeasurableSet S) (hg : ∀ ω ∈ S, good (N ω)) :
    MeasurableSet {ω | ω ∈ S ∧ labAb (N ω) (B ω) (rfun ω).toNNReal a hor l bp z = none} ∧
    MeasurableSet {ω | ω ∈ S ∧ labAb (N ω) (B ω) (rfun ω).toNNReal a hor l bp z = some false} ∧
    MeasurableSet {ω | ω ∈ S ∧ labAb (N ω) (B ω) (rfun ω).toNNReal a hor l bp z = some true} :=
  labVal_meas_sets hS (dAbW hN hB hrfun hor horReal hhor hhr0 l a z hS hg)
    (dJbW hN hB hrfun hor horReal hhor hhr0 l a z hS hg) bp

def shiftArrW {F : Ω → ℤ → WithBot ℝ} {lab : Ω → ℤ → Option Bool}
    (hF : ∀ z, WbMeas S (fun ω => F ω z))
    (hLab : ∀ (z : ℤ) (b0 : Bool), MeasurableSet {ω | ω ∈ S ∧ lab ω z = some b0})
    (hS : MeasurableSet S) (y : ℤ) :
    WbMeas S (fun ω => PriceSample.shiftArr (F ω) (lab ω) y) := by
  have hC1 : MeasurableSet ({ω | lab ω y = some true} ∩ S) := by
    have he : {ω | lab ω y = some true} ∩ S = {ω | ω ∈ S ∧ lab ω y = some true} := by
      ext ω; simp [and_comm]
    rw [he]; exact hLab y true
  have hC2 : MeasurableSet ({ω | lab ω (y + 1) = some true} ∩ S) := by
    have he : {ω | lab ω (y + 1) = some true} ∩ S = {ω | ω ∈ S ∧ lab ω (y + 1) = some true} := by
      ext ω; simp [and_comm]
    rw [he]; exact hLab (y + 1) true
  have i1 := WbMeas.iteW hC1 hS (WbMeas.botW (S := S)) (hF y)
  have i2 := WbMeas.iteW hC2 hS (hF (y + 1)) (WbMeas.botW (S := S))
  apply WbMeas.congr (WbMeas.maxW i1 i2)
  intro ω hωS
  by_cases hc1 : lab ω y = some true <;>
    by_cases hc2 : lab ω (y + 1) = some true <;>
      simp [PriceSample.shiftArr, hc1, hc2]

lemma good_zero_counts : Graphical.good (0 : Counts) := by
  have hring : ∀ (a : ℤ) (t : Time), ¬ ring (0 : Counts) a t := by
    intro a t hr
    have h2 := hr.2
    simp at h2
  refine ⟨?_, ?_⟩
  · intro a
    refine ⟨rfl, ?_, IsCadlag.const, ?_, ?_⟩
    · intro s t hst; simp
    · intro T
      apply (Set.finite_empty : (∅ : Set Time).Finite).subset
      intro t ht
      simp only [Set.mem_ofPred_eq] at ht
      exact absurd ht.2 (hring a t)
    · intro t ht; exact absurd ht (hring a t)
  · intro s t hst x
    refine ⟨0, ?_⟩
    intro hc
    simp only [chain] at hc
    obtain ⟨u, hu, j, hj, hr, -⟩ := hc
    exact hring _ _ hr

def hMaxBW (hN : Measurable N) (hB : Measurable B) (hS : MeasurableSet S)
    (hg : ∀ ω ∈ S, good (N ω)) {rfun : Ω → ℝ} (hrfun : Measurable rfun)
    (hrpos : ∀ ω ∈ S, (0 : ℝ) < rfun ω) (y : ℤ) :
    WbMeas S (fun ω => PassBefore.hMaxB (N ω) (B ω) (rfun ω).toNNReal y) := by
  let N' : Ω → Counts := fun ω => if ω ∈ S then N ω else 0
  let B' : Ω → Bits := fun ω => if ω ∈ S then B ω else fun _ => false
  let f' : Ω → ℝ := fun ω => if ω ∈ S then rfun ω else 1
  have hN' : Measurable N' := Measurable.ite hS hN measurable_const
  have hB' : Measurable B' := Measurable.ite hS hB measurable_const
  have hf' : Measurable f' := Measurable.ite hS hrfun measurable_const
  have hg' : ∀ ω, good (N' ω) := by
    intro ω
    by_cases hω : ω ∈ S
    · simp only [N', ite_eq_left hω]; exact hg ω hω
    · simp only [N', ite_eq_right hω]; exact good_zero_counts
  have hpos' : ∀ ω, (0 : ℝ) < f' ω := by
    intro ω
    by_cases hω : ω ∈ S
    · simp only [f', ite_eq_left hω]; exact hrpos ω hω
    · simp only [f', ite_eq_right hω]; norm_num
  have hbase := PassBefore.hMaxB_meas hN' hB' hg' hf' hpos' y
  apply WbMeas.congr (ofSub hbase (Set.subset_univ S))
  intro ω hω
  simp only [N', B', f', ite_eq_left hω]

lemma bridgeAt_eq_bot_of_far (n : Counts) (b : Bits) (u : Time) {a y : ℤ}
    (hy1 : y ≠ a) (hy2 : y ≠ a - 1) (hy3 : y ≠ a + 1) :
    bridgeAt n b u a y = ⊥ := by
  rw [bridgeAt_by_bit]
  by_cases hm : b (a, leftLim (n a) u) = true <;> simp [hm, hy1, hy2, hy3]

lemma fAb_support_finite {n : Counts} {b : Bits} (hn : good n) (u hor : Time) (a : ℤ)
    (l : Ordered.Offers) (bp : ℝ) :
    {z : ℤ | fAb n b u a hor l bp z ≠ ⊥}.Finite := by
  have hF := PriceTable.fArr_support_finite_all (b := b) hn u hor l bp
  have htriple : ({a - 1, a, a + 1} : Set ℤ).Finite :=
    ((Set.finite_singleton (a + 1)).insert a).insert (a - 1)
  apply (hF.union htriple).subset
  intro z hz
  change fAb n b u a hor l bp z ≠ ⊥ at hz
  by_cases hzF : PriceSample.fArr n b u hor l bp z ≠ ⊥
  · exact Set.mem_union_left _ hzF
  · have hzFb : PriceSample.fArr n b u hor l bp z = ⊥ := not_not.mp hzF
    by_cases hzA : z ∈ ({a - 1, a, a + 1} : Set ℤ)
    · exact Set.mem_union_right _ hzA
    · exfalso
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hzA
      have hbr : bridgeAt n b u a z = ⊥ :=
        bridgeAt_eq_bot_of_far n b u hzA.2.1 hzA.1 hzA.2.2
      have hdA : PriceSample.dA n b u hor l z = ⊥ :=
        (WbMeas.max_bot_iff _ _).mp hzFb |>.1
      have hdJ : PriceSample.dJ n b u hor l z = ⊥ :=
        (wb_add_bot_iff _ _).mp ((WbMeas.max_bot_iff _ _).mp hzFb |>.2)
      apply hz
      simp [fAb, dAb, dJb, hdA, hdJ, hbr]

/-- Left-limit shifted maximum at cut `u` parameterized by a candidate ring site `a`. -/
def gLeftBot (n : Counts) (b : Bits) (u : Time) (a : ℤ) (hor : Time)
    (l : Ordered.Offers) (bp : ℝ) : WithBot ℝ :=
  gSup (PriceSample.shiftArr (fAb n b u a hor l bp) (labAb n b u a hor l bp))
    (PassBefore.hMaxB n b u)

lemma gLeftBot_range_finite {n : Counts} {b : Bits} (hn : good n) (u hor : Time)
    (a : ℤ) (l : Ordered.Offers) (bp : ℝ) :
    (Set.range (fun y : ℤ =>
      PriceSample.shiftArr (fAb n b u a hor l bp) (labAb n b u a hor l bp) y +
        PassBefore.hMaxB n b u y)).Finite := by
  apply gSup_range_finite
  have hF := fAb_support_finite (b := b) hn u hor a l bp
  apply (hF.union (hF.image (fun z => z - 1))).subset
  exact shiftArr_support_subset (S := {z : ℤ | fAb n b u a hor l bp z ≠ ⊥})
    (fun z hz => hz)

def gLeftBotW (hN : Measurable N) (hB : Measurable B) (hS : MeasurableSet S)
    (hg : ∀ ω ∈ S, good (N ω)) {rfun : Ω → ℝ} (hrfun : Measurable rfun)
    (hrpos : ∀ ω ∈ S, (0 : ℝ) < rfun ω) (hor : Time) (horReal : ℝ)
    (hhor : (hor : ℝ) = horReal) (hhr0 : 0 ≤ horReal) (l : Ordered.Offers)
    (a : ℤ) (bp : ℝ) :
    WbMeas S (fun ω => gLeftBot (N ω) (B ω) (rfun ω).toNNReal a hor l bp) := by
  have hF : ∀ z, WbMeas S (fun ω => fAb (N ω) (B ω) (rfun ω).toNNReal a hor l bp z) :=
    fun z => fAbW hN hB hrfun hor horReal hhor hhr0 l a bp z hS hg
  have hLab : ∀ (z : ℤ) (b0 : Bool),
      MeasurableSet {ω | ω ∈ S ∧ labAb (N ω) (B ω) (rfun ω).toNNReal a hor l bp z = some b0} := by
    intro z b0
    cases b0 with
    | false => exact (labAb_meas_sets hN hB hrfun hor horReal hhor hhr0 l a bp z hS hg).2.1
    | true => exact (labAb_meas_sets hN hB hrfun hor horReal hhor hhr0 l a bp z hS hg).2.2
  have hPb : ∀ y, WbMeas S (fun ω =>
      PriceSample.shiftArr (fAb (N ω) (B ω) (rfun ω).toNNReal a hor l bp)
        (labAb (N ω) (B ω) (rfun ω).toNNReal a hor l bp) y) :=
    fun y => shiftArrW hF hLab hS y
  have hvW (y : ℤ) : WbMeas S (fun ω =>
      PriceSample.shiftArr (fAb (N ω) (B ω) (rfun ω).toNNReal a hor l bp)
        (labAb (N ω) (B ω) (rfun ω).toNNReal a hor l bp) y +
        PassBefore.hMaxB (N ω) (B ω) (rfun ω).toNNReal y) :=
    WbMeas.addW (hPb y) (hMaxBW hN hB hS hg hrfun hrpos y)
  unfold gLeftBot gSup
  apply WbMeas.sSupZ hS hvW
  intro ω hω
  exact gLeftBot_range_finite (hg ω hω) _ _ _ l bp

end BelowMeas

end TetrominoDeposition.Exchange.PriceIdentity
