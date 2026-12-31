/-
Le Chen. Measurability of the counted pair set (Regular field counted).
Uses Diameter.Read and CuttingPlanarity readers.
-/
module

public import TetrominoDeposition.Exchange.PriceTable.WbMeas
public import TetrominoDeposition.Shells.Diameter.Read
public import TetrominoDeposition.Shells.Diameter.ReadSite
public import TetrominoDeposition.Shells.Diameter.ReadProbe
public import TetrominoDeposition.Shells.CuttingPlanarity.Cutting
public import TetrominoDeposition.Cell.HalfSwapLaw

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology Classical

namespace TetrominoDeposition.Exchange.PriceTable

open Graphical Cell
open TetrominoDeposition.Shells
open TetrominoDeposition.Shells.Diameter
open TetrominoDeposition.Shells.CuttingPlanarity (cutting)

/-- The clock axis `(0, store)` used by `countedAt`. -/
def axPair (n : Counts) (b : Bits) : AxisZ :=
  (0, Cell.storeField (Cell.fieldOf n b))

lemma regular_const_zero : Graphical.regular (fun _ _ => (0 : ℕ)) := by
  have hring : ∀ (a : ℤ) (t : Time), ¬ Graphical.ring (fun _ _ => (0 : ℕ)) a t := by
    intro a t h
    have hl : leftLim (fun _ : Time => (0 : ℕ)) t = 0 := by
      by_cases ht : t = 0
      · subst ht
        exact leftLim_eq_of_isBot (fun _ => bot_le)
      · have h0t : (0 : Time) < t := lt_of_le_of_ne bot_le (Ne.symm ht)
        have : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, h0t⟩
        apply leftLim_eq_of_tendsto
        exact tendsto_const_nhds
    have h' : (0 : Time) < t ∧ leftLim (fun _ : Time => (0 : ℕ)) t < 0 := h
    rw [hl] at h'
    exact (lt_irrefl (0 : ℕ)) h'.2
  intro a
  refine ⟨rfl, monotone_const, IsCadlag.const, ?_, ?_⟩
  · intro T
    have he : {t : Time | t ≤ T ∧ Graphical.ring (fun _ _ => (0 : ℕ)) a t} = ∅ := by
      ext t
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨-, hr⟩
      exact hring a t hr
    rw [he]
    exact Set.finite_empty
  · intro t ht
    exact (hring a t ht).elim

lemma store_zero_counts :
    (0 : Cell.RecordZ) = Cell.storeField (Cell.fieldOf (fun _ _ => (0 : ℕ)) (fun _ => false)) := by
  funext p t
  unfold Cell.storeField Cell.fieldOf Cell.stream Cell.splitAt Cell.splitCount
  simp [Cell.hits]

lemma regularAxis_axPair {n : Counts} (hn : Graphical.good n) (b : Bits) :
    RegularAxis (axPair n b) := by
  refine ⟨fun _ _ => (0 : ℕ), n, (fun _ => false), b, regular_const_zero, hn.1, ?_⟩
  rw [axPair, ← store_zero_counts]

lemma before_le_before_iff (x y : ℝ) :
    (Shells.before x : Layer) ≤ Shells.before y ↔ x ≤ y := by
  simp only [Shells.before, Prod.Lex.toLex_le_toLex']
  constructor
  · rintro ⟨h, -⟩
    exact h
  · intro h
    exact ⟨h, fun _ => le_rfl⟩

lemma isLayer_before (x : ℝ) :
    IsLayer (none : ZeroOption) (Shells.before x) := .inl rfl

/-- Countable probe model for two paths sharing a site at some ordinary layer in `[top, lay]`. -/
def eqInWindow (top lay bot : Layer) (i1 i2 : Script) : Set AxisZ :=
  {X | ∃ k : Probe,
    top ≤ probe top lay k X ∧ probe top lay k X ≤ lay ∧
      (readHistory top bot i1 X).site (probe top lay k X) =
        (readHistory top bot i2 X).site (probe top lay k X)}

lemma eqInWindow_meas (top lay bot : Layer) (i1 i2 : Script) :
    MeasurableSet (eqInWindow top lay bot i1 i2) := by
  apply test_exists
  intro k
  exact ((layer_const top).le (probe_read top lay k)).inter
    (((probe_read top lay k).le (layer_const lay)).inter
      (measurableSet_eq_fun (read_site top bot i1 (probe_read top lay k))
        (read_site top bot i2 (probe_read top lay k))))

lemma apart_iff {X : AxisZ} {top lay bot : Layer} {i1 i2 : Script}
    (hX : RegularAxis X) (hi1 : X ∈ readSet top bot i1) (hi2 : X ∈ readSet top bot i2)
    (htop : IsLayer none top) (hlay : IsLayer none lay) (_hbot : IsLayer none bot)
    (htl : top ≤ lay) (hlb : lay ≤ bot) :
    ((readHistory top bot i1 X).restrict top lay).Apart
      ((readHistory top bot i2 X).restrict top lay) none ↔
      X ∉ eqInWindow top lay bot i1 i2 := by
  let p := readHistory top bot i1 X
  let q := readHistory top bot i2 X
  have hp : p.Across X none top bot := readHistory_valid hX hi1
  have hq : q.Across X none top bot := readHistory_valid hX hi2
  have hW : p.Within top lay := ⟨hp.2.1.le, htl, by rw [hp.2.2]; exact hlb⟩
  have hWq : q.Within top lay := ⟨hq.2.1.le, htl, by rw [hq.2.2]; exact hlb⟩
  obtain ⟨hpr, hsiteP⟩ := (cutting X).1 p none hp.1 top lay htop hlay hW
  obtain ⟨hqr, hsiteQ⟩ := (cutting X).1 q none hq.1 top lay htop hlay hWq
  have hpfirst : (p.restrict top lay).first = top := hpr.2.1
  have hplast : (p.restrict top lay).last = lay := hpr.2.2
  have hqfirst : (q.restrict top lay).first = top := hqr.2.1
  have hqlast : (q.restrict top lay).last = lay := hqr.2.2
  constructor
  · intro hA hE
    obtain ⟨k, hkl, hku, hkeq⟩ := hE
    let c := probe top lay k X
    have hcIs : IsLayer none c := probe_isLayer htop hlay k X
    have hcmem : c ∈ Icc top lay := ⟨hkl, hku⟩
    have hOnP : (p.restrict top lay).On none c := by
      rw [History.On, hpfirst, hplast]
      exact ⟨hcIs, hcmem⟩
    have hOnQ : (q.restrict top lay).On none c := by
      rw [History.On, hqfirst, hqlast]
      exact ⟨hcIs, hcmem⟩
    have hsP : (p.restrict top lay).site c = p.site c := hsiteP c hcmem
    have hsQ : (q.restrict top lay).site c = q.site c := hsiteQ c hcmem
    apply hA c
    exact ⟨hOnP, hOnQ, by rw [hsP, hsQ]; exact hkeq⟩
  · intro hN c hM
    have hcIs : IsLayer none c := hM.1.1
    have hcmem : c ∈ Icc top lay := by
      have h1 := hM.1.2
      rw [hpfirst, hplast] at h1
      exact h1
    obtain ⟨j, hjIs, hjl, hjc, hjeP, hjeQ⟩ :=
      probe_pair hX hp.1 hq.1 htop hcmem.1 lay
    have hsP : (p.restrict top lay).site c = p.site c := hsiteP c hcmem
    have hsQ : (q.restrict top lay).site c = q.site c := hsiteQ c hcmem
    have hcsites : p.site c = q.site c := by
      rw [← hsP, ← hsQ]
      exact hM.2.2
    apply hN
    exact ⟨j, hjl, hjc.trans hcmem.2, by rw [hjeP, hjeQ, hcsites]⟩

lemma axPair_meas {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {α : unitInterval} {N : Ω → Counts} {B : Ω → Bits}
    (hMC : MarkedClocks α P N B) : Measurable (fun ω => axPair (N ω) (B ω)) := by
  have hs : (fun ω => Cell.storeField (Cell.fieldOf (N ω) (B ω))) = Cell.stored N B := rfl
  exact measurable_const.prodMk (hs ▸ Cell.stored_meas hMC)

def layL (horReal : ℝ) (tQ : ℚ) : Layer := Shells.before (-(horReal - (tQ : ℝ)))
def topL (horReal : ℝ) : Layer := Shells.before (-horReal)
def botL : Layer := Shells.before (0 : ℝ)

def countedCand (N : Ω → Counts) (B : Ω → Bits) (_hor : Time) (horReal : ℝ)
    (l : Ordered.Offers) (D : ℝ) (i x : ℤ) (S : Set Ω) (rA rB : Ω → ℝ)
    (tQ : ℚ) (k : Fin l.size) (x' : ℤ) (i1 i2 : Script) : Set Ω :=
  {ω | ω ∈ S} ∩
  ({_ω | (i : ℝ) ≤ (tQ : ℝ) ∧ (tQ : ℝ) < (i : ℝ) + 1 ∧ 0 < (tQ : ℝ) ∧ (tQ : ℝ) < horReal} ∩
  ({_ω | |(x : ℝ) - (x' : ℝ)| ≤ Real.rpow (Real.log (2 + horReal)) D} ∩
  ({ω | axPair (N ω) (B ω) ∈ readSet (topL horReal) botL i1} ∩
  ({ω | axPair (N ω) (B ω) ∈ readSet (topL horReal) botL i2} ∩
  ({ω | l.site k = (readHistory (topL horReal) botL i1 (axPair (N ω) (B ω))).start} ∩
  ({ω | (readHistory (topL horReal) botL i2 (axPair (N ω) (B ω))).start = l.j} ∩
  ({ω | (readHistory (topL horReal) botL i1 (axPair (N ω) (B ω))).site (layL horReal tQ) = x} ∩
  ({ω | (readHistory (topL horReal) botL i2 (axPair (N ω) (B ω))).site (layL horReal tQ) = x'} ∩
  ({ω | axPair (N ω) (B ω) ∉ eqInWindow (topL horReal) (layL horReal tQ) botL i1 i2} ∩
  ({ω | rA ω - (l.offer k + ((readHistory (topL horReal) botL i1 (axPair (N ω) (B ω))).reward : ℝ)) ≤
      Real.rpow (Real.log (2 + horReal)) D} ∩
  ({ω | rB ω - ((readHistory (topL horReal) botL i2 (axPair (N ω) (B ω))).reward : ℝ) ≤
      Real.rpow (Real.log (2 + horReal)) D})))))))))))

lemma countedCand_meas {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {α : unitInterval} {N : Ω → Counts} {B : Ω → Bits}
    (hMC : MarkedClocks α P N B) (hor : Time) (horReal : ℝ)
    (l : Ordered.Offers) (D : ℝ) (i x : ℤ) (S : Set Ω) (hS : MeasurableSet S)
    (rA rB : Ω → ℝ) (hrA : Measurable rA) (hrB : Measurable rB)
    (tQ : ℚ) (k : Fin l.size) (x' : ℤ) (i1 i2 : Script) :
    MeasurableSet (countedCand N B hor horReal l D i x S rA rB tQ k x' i1 i2) := by
  have hax := axPair_meas hMC
  have hst1 : Measurable (fun ω => (readHistory (topL horReal) botL i1 (axPair (N ω) (B ω))).start) :=
    (read_start _ _ _).comp hax
  have hst2 : Measurable (fun ω => (readHistory (topL horReal) botL i2 (axPair (N ω) (B ω))).start) :=
    (read_start _ _ _).comp hax
  have hs1 : Measurable (fun ω => (readHistory (topL horReal) botL i1 (axPair (N ω) (B ω))).site (layL horReal tQ)) :=
    (read_site _ _ i1 (layer_const (layL horReal tQ))).comp hax
  have hs2 : Measurable (fun ω => (readHistory (topL horReal) botL i2 (axPair (N ω) (B ω))).site (layL horReal tQ)) :=
    (read_site _ _ i2 (layer_const (layL horReal tQ))).comp hax
  have hint : Measurable (fun z : ℤ => (z : ℝ)) := measurable_of_countable _
  have hrew1 : Measurable (fun ω =>
      ((readHistory (topL horReal) botL i1 (axPair (N ω) (B ω))).reward : ℝ)) :=
    hint.comp ((read_reward _ _ _).comp hax)
  have hrew2 : Measurable (fun ω =>
      ((readHistory (topL horReal) botL i2 (axPair (N ω) (B ω))).reward : ℝ)) :=
    hint.comp ((read_reward _ _ _).comp hax)
  unfold countedCand
  refine MeasurableSet.inter hS (MeasurableSet.inter (test_const _) (MeasurableSet.inter (test_const _) ?_))
  refine MeasurableSet.inter ((readSet_meas _ _ i1).preimage hax) ?_
  refine MeasurableSet.inter ((readSet_meas _ _ i2).preimage hax) ?_
  refine MeasurableSet.inter (measurableSet_eq_fun measurable_const hst1) ?_
  refine MeasurableSet.inter (measurableSet_eq_fun hst2 measurable_const) ?_
  refine MeasurableSet.inter (measurableSet_eq_fun hs1 measurable_const) ?_
  refine MeasurableSet.inter (measurableSet_eq_fun hs2 measurable_const) ?_
  refine MeasurableSet.inter ((eqInWindow_meas _ _ _ i1 i2).compl.preimage hax) ?_
  exact (measurableSet_le (hrA.sub (measurable_const.add hrew1)) measurable_const).inter
    (measurableSet_le (hrB.sub hrew2) measurable_const)

lemma countedAt_sec_meas {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {α : unitInterval} {N : Ω → Counts} {B : Ω → Bits}
    (hMC : MarkedClocks α P N B) (hor : Time) (horReal : ℝ)
    (l : Ordered.Offers) (D : ℝ) (i x : ℤ)
    {S : Set Ω} (hS : MeasurableSet S) (hg : ∀ ω ∈ S, Graphical.good (N ω)) :
    MeasurableSet {ω | ω ∈ S ∧ PriceSample.countedAt (N ω) (B ω) hor horReal l D i x} := by
  have hN : Measurable N := hMC.1.1
  have hB : Measurable B := hMC.2.1
  let rA : Ω → ℝ := (WbMeas.mABotW hN hB hor l hS hg).valR
  let rB : Ω → ℝ := (WbMeas.mJBotW hN hB hor l hS hg).valR
  have hrA : Measurable rA := (WbMeas.mABotW hN hB hor l hS hg).val_meas
  have hrB : Measurable rB := (WbMeas.mJBotW hN hB hor l hS hg).val_meas
  have hrAeq (ω : Ω) (hωS : ω ∈ S) : PriceSample.mAVal (N ω) (B ω) hor l = rA ω :=
    (WbMeas.mABotW hN hB hor l hS hg).val_eq ω hωS
  have hrBeq (ω : Ω) (hωS : ω ∈ S) : PriceSample.mJVal (N ω) (B ω) hor l = rB ω :=
    (WbMeas.mJBotW hN hB hor l hS hg).val_eq ω hωS
  have heq : {ω | ω ∈ S ∧ PriceSample.countedAt (N ω) (B ω) hor horReal l D i x} =
      ⋃ tQ : ℚ, ⋃ k : Fin l.size, ⋃ x' : ℤ, ⋃ i1 : Script, ⋃ i2 : Script,
        countedCand N B hor horReal l D i x S rA rB tQ k x' i1 i2 := by
    ext ω
    constructor
    · intro h
      obtain ⟨hωS, tQ, ht1, ht2, ht3, ht4, k, p, q, x', hAcP, hAcQ,
        hstP, hstQ, hsP, hsQ, hdist, hApart, hsl1, hsl2⟩ := h
      have hXreg : RegularAxis (axPair (N ω) (B ω)) := regularAxis_axPair (hg ω hωS) (B ω)
      obtain ⟨i1, hi1, he1⟩ := (readHistory_iff (p := p) (a := topL horReal) (b := botL) hXreg).mp hAcP
      obtain ⟨i2, hi2, he2⟩ := (readHistory_iff (p := q) (a := topL horReal) (b := botL) hXreg).mp hAcQ
      have hAp' : ((readHistory (topL horReal) botL i1 (axPair (N ω) (B ω))).restrict (topL horReal) (layL horReal tQ)).Apart
          ((readHistory (topL horReal) botL i2 (axPair (N ω) (B ω))).restrict (topL horReal) (layL horReal tQ)) none := by
        rw [he1, he2]
        exact hApart
      have hnotE := (apart_iff hXreg hi1 hi2
        (isLayer_before (-horReal)) (isLayer_before (-(horReal - (tQ : ℝ)))) (isLayer_before (0 : ℝ))
        ((before_le_before_iff _ _).mpr (by linarith))
        ((before_le_before_iff _ _).mpr (by linarith))).mp hAp'
      apply Set.mem_iUnion.mpr; refine ⟨tQ, ?_⟩
      apply Set.mem_iUnion.mpr; refine ⟨k, ?_⟩
      apply Set.mem_iUnion.mpr; refine ⟨x', ?_⟩
      apply Set.mem_iUnion.mpr; refine ⟨i1, ?_⟩
      apply Set.mem_iUnion.mpr; refine ⟨i2, ?_⟩
      have e6 : l.site k = (readHistory (topL horReal) botL i1 (axPair (N ω) (B ω))).start := by
        rw [he1]; exact hstP
      have e7 : (readHistory (topL horReal) botL i2 (axPair (N ω) (B ω))).start = l.j := by
        rw [he2]; exact hstQ
      have e8 : (readHistory (topL horReal) botL i1 (axPair (N ω) (B ω))).site (layL horReal tQ) = x := by
        rw [he1]; exact hsP
      have e9 : (readHistory (topL horReal) botL i2 (axPair (N ω) (B ω))).site (layL horReal tQ) = x' := by
        rw [he2]; exact hsQ
      have e11 : rA ω - (l.offer k + ((readHistory (topL horReal) botL i1 (axPair (N ω) (B ω))).reward : ℝ)) ≤
          Real.rpow (Real.log (2 + horReal)) D := by
        rw [← hrAeq ω hωS, he1]; exact hsl1
      have e12 : rB ω - ((readHistory (topL horReal) botL i2 (axPair (N ω) (B ω))).reward : ℝ) ≤
          Real.rpow (Real.log (2 + horReal)) D := by
        rw [← hrBeq ω hωS, he2]; exact hsl2
      exact ⟨hωS, ⟨ht1, ht2, ht3, ht4⟩, hdist, hi1, hi2, e6, e7, e8, e9, hnotE, e11, e12⟩
    · intro h
      simp only [Set.mem_iUnion] at h
      obtain ⟨tQ, k, x', i1, i2, hc⟩ := h
      have c1 : ω ∈ S := hc.1
      have c2 : (i : ℝ) ≤ (tQ : ℝ) ∧ (tQ : ℝ) < (i : ℝ) + 1 ∧ 0 < (tQ : ℝ) ∧ (tQ : ℝ) < horReal := hc.2.1
      have c3 : |(x : ℝ) - (x' : ℝ)| ≤ Real.rpow (Real.log (2 + horReal)) D := hc.2.2.1
      have c4 : axPair (N ω) (B ω) ∈ readSet (topL horReal) botL i1 := hc.2.2.2.1
      have c5 : axPair (N ω) (B ω) ∈ readSet (topL horReal) botL i2 := hc.2.2.2.2.1
      have c6 : l.site k = (readHistory (topL horReal) botL i1 (axPair (N ω) (B ω))).start := hc.2.2.2.2.2.1
      have c7 : (readHistory (topL horReal) botL i2 (axPair (N ω) (B ω))).start = l.j := hc.2.2.2.2.2.2.1
      have c8 : (readHistory (topL horReal) botL i1 (axPair (N ω) (B ω))).site (layL horReal tQ) = x := hc.2.2.2.2.2.2.2.1
      have c9 : (readHistory (topL horReal) botL i2 (axPair (N ω) (B ω))).site (layL horReal tQ) = x' := hc.2.2.2.2.2.2.2.2.1
      have c10 : axPair (N ω) (B ω) ∉ eqInWindow (topL horReal) (layL horReal tQ) botL i1 i2 := hc.2.2.2.2.2.2.2.2.2.1
      have c11 : rA ω - (l.offer k + ((readHistory (topL horReal) botL i1 (axPair (N ω) (B ω))).reward : ℝ)) ≤
          Real.rpow (Real.log (2 + horReal)) D := hc.2.2.2.2.2.2.2.2.2.2.1
      have c12 : rB ω - ((readHistory (topL horReal) botL i2 (axPair (N ω) (B ω))).reward : ℝ) ≤
          Real.rpow (Real.log (2 + horReal)) D := hc.2.2.2.2.2.2.2.2.2.2.2
      have hωS : ω ∈ S := c1
      have hXreg : RegularAxis (axPair (N ω) (B ω)) := regularAxis_axPair (hg ω hωS) (B ω)
      refine ⟨hωS, tQ, c2.1, c2.2.1, c2.2.2.1, c2.2.2.2, k,
        readHistory (topL horReal) botL i1 (axPair (N ω) (B ω)),
        readHistory (topL horReal) botL i2 (axPair (N ω) (B ω)), x', ?_⟩
      refine ⟨readHistory_valid hXreg c4, readHistory_valid hXreg c5, c6, c7, c8, c9, c3, ?_, ?_, ?_⟩
      · apply (apart_iff hXreg c4 c5
          (isLayer_before (-horReal)) (isLayer_before (-(horReal - (tQ : ℝ)))) (isLayer_before (0 : ℝ))
          ((before_le_before_iff _ _).mpr (by linarith [c2.2.2.1]))
          ((before_le_before_iff _ _).mpr (by linarith [c2.2.2.2]))).mpr
        exact c10
      · rw [hrAeq ω hωS]; exact c11
      · rw [hrBeq ω hωS]; exact c12
  rw [heq]
  apply MeasurableSet.iUnion; intro tQ
  apply MeasurableSet.iUnion; intro k
  apply MeasurableSet.iUnion; intro x'
  apply MeasurableSet.iUnion; intro i1
  apply MeasurableSet.iUnion; intro i2
  exact countedCand_meas hMC hor horReal l D i x S hS rA rB hrA hrB tQ k x' i1 i2

lemma counted_meas {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {α : unitInterval} {N : Ω → Counts} {B : Ω → Bits}
    (hMC : MarkedClocks α P N B) (hor : Time) (horReal : ℝ)
    (l : Ordered.Offers) (D : ℝ)
    {S : Set Ω} (hS : MeasurableSet S) (hg : ∀ ω ∈ S, Graphical.good (N ω)) :
    MeasurableSet {z : (ℤ × ℤ) × Ω |
      z.2 ∈ S ∧ PriceSample.countedAt (N z.2) (B z.2) hor horReal l D z.1.1 z.1.2} := by
  let A : ℤ → ℤ → Set Ω := fun i x =>
    {ω | ω ∈ S ∧ PriceSample.countedAt (N ω) (B ω) hor horReal l D i x}
  have hA (i x : ℤ) : MeasurableSet (A i x) := countedAt_sec_meas hMC hor horReal l D i x hS hg
  have heq : {z : (ℤ × ℤ) × Ω |
      z.2 ∈ S ∧ PriceSample.countedAt (N z.2) (B z.2) hor horReal l D z.1.1 z.1.2} =
      ⋃ i : ℤ, ⋃ x : ℤ, ({(i, x)} : Set (ℤ × ℤ)) ×ˢ A i x := by
    ext z
    simp only [Set.mem_iUnion, Set.mem_prod, Set.mem_singleton_iff]
    constructor
    · intro h
      refine ⟨z.1.1, z.1.2, ?_, h⟩
      exact Prod.ext rfl rfl
    · rintro ⟨i, x, hzx, hmem⟩
      have hi : z.1.1 = i := congrArg Prod.fst hzx
      have hx : z.1.2 = x := congrArg Prod.snd hzx
      subst i
      subst x
      exact hmem
  rw [heq]
  apply MeasurableSet.iUnion; intro i
  apply MeasurableSet.iUnion; intro x
  exact (measurableSet_singleton (i, x)).prod (hA i x)

end TetrominoDeposition.Exchange.PriceTable
