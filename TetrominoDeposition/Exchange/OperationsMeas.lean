/-
Le Chen. Second statement. The maps are measurable, and the clauses `Operations` hold.
Book, Chapter 16.
-/
module

public import TetrominoDeposition.Exchange.OperationsTests

@[expose] public section
noncomputable section

open Function Set MeasureTheory
open scoped Classical

namespace TetrominoDeposition.Exchange.Ops

open Shells
open Cell (AxisZ RecordZ Copies Horizon Tag splice refill exchangeAt fillAt)
open Graphical (test_forall)

variable {b : Horizon}

lemma splice_meas (b : Horizon) : Measurable fun w : RecordZ × RecordZ => splice b w.1 w.2 := by
  unfold splice
  fun_prop

lemma refill_meas (b : Horizon) : Measurable fun w : AxisZ × AxisZ => refill b w.1 w.2 :=
  ((splice_meas b).comp (measurable_fst.fst.prodMk measurable_snd.fst)).prodMk
    ((splice_meas b).comp (measurable_fst.snd.prodMk measurable_snd.snd))

lemma exchangeAt_meas (b : Horizon) : Measurable (exchangeAt b) :=
  ((refill_meas b).comp (measurable_fst.prodMk measurable_snd)).prodMk
    ((refill_meas b).comp (measurable_snd.prodMk measurable_fst))

lemma fillAt_meas (b : Horizon) : Measurable fun w : Copies × Copies => fillAt b w.1 w.2 :=
  ((refill_meas b).comp (measurable_fst.fst.prodMk measurable_snd.fst)).prodMk
    ((refill_meas b).comp (measurable_fst.snd.prodMk measurable_snd.snd))

variable {C : ℝ → ℤ → AxisZ → AxisZ} (hC : Translates C)
  (hm : Measurable fun w : ℝ × ℤ × AxisZ => C w.1 w.2.1 w.2.2) (A : ℝ)

include hm in
lemma view_meas : Measurable (view C A) := by
  have h1 : Measurable fun z : Pairs => (z.1.1.1-A,z.1.1.2,z.2.1.1) :=
    (measurable_fst.fst.fst.sub_const A).prodMk
      (measurable_fst.fst.snd.prodMk (measurable_subtypeVal.comp measurable_snd.fst))
  have h2 : Measurable fun z : Pairs => (z.1.2.1-A,z.1.2.2,z.2.2.1) :=
    (measurable_fst.snd.fst.sub_const A).prodMk
      (measurable_fst.snd.snd.prodMk (measurable_subtypeVal.comp measurable_snd.snd))
  exact (hm.comp h1).prodMk (hm.comp h2)

lemma values_meas : Measurable values :=
  (measurable_subtypeVal.comp measurable_fst).prodMk (measurable_subtypeVal.comp measurable_snd)

section Compose

variable {S : Type*} [MeasurableSpace S] {F : S → Copies} {O : S → Cut × Cut} {K : S → Pairs}

lemma at_meas (hF : Measurable F) (hO : Measurable O)
    (hl : ∀ s, LooseAxis (F s).1 ∧ LooseAxis (F s).2) : MeasurableSet {s | F s ∈ At A (O s)} := by
  have := test_meas hF (hO.fst.fst.sub_const A) (hO.snd.fst.sub_const A)
  convert this using 1
  ext s
  exact (test_iff (hl s).1 (hl s).2).symm

lemma put_in {o : Cut × Cut} {W : Copies} {z : Pairs} (h : W ∈ At A o) :
    put hC A o W z = (o,⟨C (-(o.1.1-A)) (-o.1.2) W.1,(hC _ _ _ h.1.1).1⟩,
      ⟨C (-(o.2.1-A)) (-o.2.2) W.2,(hC _ _ _ h.1.2).1⟩) := dite_eq_left h

lemma put_out {o : Cut × Cut} {W : Copies} {z : Pairs} (h : W ∉ At A o) :
    put hC A o W z = z := dite_eq_right h

include hm in
lemma put_meas (hF : Measurable F) (hO : Measurable O) (hK : Measurable K)
    (hV : MeasurableSet {s | F s ∈ At A (O s)}) :
    Measurable fun s => put hC A (O s) (F s) (K s) := by
  have g1 : Measurable fun s => C (-((O s).1.1-A)) (-(O s).1.2) (F s).1 :=
    hm.comp ((hO.fst.fst.sub_const A).neg.prodMk (hO.fst.snd.neg.prodMk hF.fst))
  have g2 : Measurable fun s => C (-((O s).2.1-A)) (-(O s).2.2) (F s).2 :=
    hm.comp ((hO.snd.fst.sub_const A).neg.prodMk (hO.snd.snd.neg.prodMk hF.snd))
  have k1 : Measurable fun s => (K s).2.1.1 := measurable_subtypeVal.comp hK.snd.fst
  have k2 : Measurable fun s => (K s).2.2.1 := measurable_subtypeVal.comp hK.snd.snd
  have e0 : (fun s => (put hC A (O s) (F s) (K s)).1) =
      fun s => if F s ∈ At A (O s) then O s else (K s).1 := by
    funext s
    by_cases h : F s ∈ At A (O s)
    · rw [put_in hC A h,ite_eq_left h]
    · rw [put_out hC A h,ite_eq_right h]
  have e1 : (fun s => (put hC A (O s) (F s) (K s)).2.1.1) =
      fun s => if F s ∈ At A (O s) then C (-((O s).1.1-A)) (-(O s).1.2) (F s).1 else (K s).2.1.1 := by
    funext s
    by_cases h : F s ∈ At A (O s)
    · rw [put_in hC A h,ite_eq_left h]
    · rw [put_out hC A h,ite_eq_right h]
  have e2 : (fun s => (put hC A (O s) (F s) (K s)).2.2.1) =
      fun s => if F s ∈ At A (O s) then C (-((O s).2.1-A)) (-(O s).2.2) (F s).2 else (K s).2.2.1 := by
    funext s
    by_cases h : F s ∈ At A (O s)
    · rw [put_in hC A h,ite_eq_left h]
    · rw [put_out hC A h,ite_eq_right h]
  have m0 : Measurable fun s => (put hC A (O s) (F s) (K s)).1 := by
    rw [e0]; exact Measurable.ite hV hO hK.fst
  have m1 : Measurable fun s => (put hC A (O s) (F s) (K s)).2.1.1 := by
    rw [e1]; exact Measurable.ite hV g1 k1
  have m2 : Measurable fun s => (put hC A (O s) (F s) (K s)).2.2.1 := by
    rw [e2]; exact Measurable.ite hV g2 k2
  have n1 : Measurable fun s => (put hC A (O s) (F s) (K s)).2.1 := measurable_comap_iff.mpr m1
  have n2 : Measurable fun s => (put hC A (O s) (F s) (K s)).2.2 := measurable_comap_iff.mpr m2
  exact m0.prodMk (n1.prodMk n2)

end Compose

include hC in
lemma view_regular (z : Pairs) : RegularAxis (view C A z).1 ∧ RegularAxis (view C A z).2 :=
  ⟨(hC _ _ _ z.2.1.2).1,(hC _ _ _ z.2.2.2).1⟩

include hC hm in
lemma good_meas : MeasurableSet (Good C A) := by
  have m1 : Measurable fun z : Pairs => z.2.1.1 := measurable_subtypeVal.comp measurable_snd.fst
  have m2 : Measurable fun z : Pairs => z.2.2.1 := measurable_subtypeVal.comp measurable_snd.snd
  have t1 : Measurable fun z : Pairs => z.1.1.1-A := measurable_fst.fst.fst.sub_const A
  have t2 : Measurable fun z : Pairs => z.1.2.1-A := measurable_fst.snd.fst.sub_const A
  have hq : MeasurableSet {z : Pairs | ∀ k, ¬ Fires z.2.1.1 (z.1.1.1-A) k ∧
      ¬ Fires z.2.2.1 (z.1.2.1-A) k} :=
    test_forall fun k => test_and (fires_meas m1 t1 k).compl (fires_meas m2 t2 k).compl
  have hv := at_meas A (view_meas hm A) (measurable_fst (α := Cut × Cut) (β := Clock × Clock))
    fun z => ⟨loose_axis (view_regular hC A z).1,loose_axis (view_regular hC A z).2⟩
  convert test_and hq hv using 1
  ext z
  refine and_congr (forall_congr' fun k => ?_) ⟨fun h => ⟨view_regular hC A z,h⟩,fun h => h.2⟩
  rw [fires_iff z.2.1.2,fires_iff z.2.2.2]

include hm in
theorem swap_meas (b : Horizon) : Measurable (swap hC A b) := by
  have hF := (exchangeAt_meas b).comp (view_meas hm A)
  refine Measurable.ite (good_meas hC hm A) (put_meas hC hm A hF measurable_fst measurable_id
    (at_meas A hF measurable_fst fun z => ?_)) measurable_id
  obtain ⟨h1,h2⟩ := view_regular hC A z
  exact ⟨loose_refill h1 h2,loose_refill h2 h1⟩

lemma zero_regular : RegularAxis (0 : Copies).1 ∧ RegularAxis (0 : Copies).2 := ⟨empty_axis,empty_axis⟩

include hC hm in
lemma fillTo_meas (b : Horizon) : Measurable fun w : Pairs × (Clock × Clock) =>
    fillTo A w.1.1 b (view C A w.1) (values w.2) := by
  have hv : Measurable fun w : Pairs × (Clock × Clock) => view C A w.1 :=
    (view_meas hm A).comp measurable_fst
  have h1 : Measurable fun w : Pairs × (Clock × Clock) => fillAt b (view C A w.1) (values w.2) :=
    (fillAt_meas b).comp (hv.prodMk (values_meas.comp measurable_snd))
  have h0 : Measurable fun w : Pairs × (Clock × Clock) => fillAt b (view C A w.1) 0 :=
    (fillAt_meas b).comp (hv.prodMk measurable_const)
  refine Measurable.ite (at_meas A h1 measurable_fst.fst fun w => ?_) h1 h0
  obtain ⟨r1,r2⟩ := view_regular hC A w.1
  exact ⟨loose_refill r1 w.2.1.2,loose_refill r2 w.2.2.2⟩

include hm in
theorem fill_meas (b : Horizon) : Measurable (uncurry (fill hC A b)) := by
  have hF := fillTo_meas hC hm A b
  refine Measurable.ite ((good_meas hC hm A).preimage measurable_fst) (put_meas hC hm A hF
    measurable_fst.fst measurable_fst (at_meas A hF measurable_fst.fst fun w => ?_)) measurable_fst
  obtain ⟨r1,r2⟩ := view_regular hC A w.1
  unfold fillTo
  split_ifs
  · exact ⟨loose_refill r1 w.2.1.2,loose_refill r2 w.2.2.2⟩
  · exact ⟨loose_refill r1 empty_axis,loose_refill r2 empty_axis⟩

include hm in
/-- All clauses at every point. -/
theorem operations : Operations C A (Good C A) (swap hC A) (fill hC A) where
  good := good_meas hC hm A
  clean _ := Iff.rfl
  swap_meas := swap_meas hC hm A
  fill_meas := fill_meas hC hm A
  cuts b z v := by
    by_cases hz : z ∈ Good C A
    · exact ⟨(swap_spec hC hz).2.1,(fill_spec hC hz v).2.1⟩
    · exact ⟨by rw [swap_off hC hz],by rw [fill_off hC hz]⟩
  off b z hz := ⟨swap_off hC hz,fill_off hC hz⟩
  swap_good b z hz := ⟨(swap_spec hC hz).1,(swap_spec hC hz).2.2⟩
  fill_good b z v hz := ⟨(fill_spec hC hz v).1,fill_form hC hz v⟩
  exact b z z' v hz hz' h hv := fill_exact hC hz hz' h v hv
  faithful z z' hz hz' h hv := faithful hC hz hz' h hv
  twice := swap_twice hC
  overwrite := fill_overwrite hC
  commute b c h := fill_swap hC h
  swaps := swap_comm hC
  inside b c h := fill_inside hC h
  outside := fill_outside hC

end TetrominoDeposition.Exchange.Ops
