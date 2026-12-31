/-
Le Chen. The chance of a block does not depend on its time, its site or its
direction. The reflected block is the first test read on the reflected clocks, since the
search of the catalogue is not symmetric. Book, Chapter 15.
-/
module

public import TetrominoDeposition.Cell.PowerReturnBlock
public import TetrominoDeposition.Cell.PowerReturnJoin
public import TetrominoDeposition.Cell.ProbeChoice
public import TetrominoDeposition.Cell.FutureRead
public import TetrominoDeposition.Cell.ReflectScore
public import TetrominoDeposition.Cell.ReflectInputs
public import TetrominoDeposition.Cell.Translations
public import TetrominoDeposition.Cell.FreshClosure
public import TetrominoDeposition.Cell.ScoreFieldLaw

@[expose] public section
noncomputable section

open Function Set MeasureTheory ProbabilityTheory

namespace TetrominoDeposition.Cell

open Graphical SpatialTest Competition Ring.Confined Ring.Lift

namespace Return

variable {n : Counts} {M : Bits} {s t : Time} {x y : ℤ} {z k : ℕ}

/-! ### The event under the symmetries -/

lemma chain_resume (h : regular n) {a : Time} {w W : Set Time} {j : ℕ}
    (hw : moved a w W) (hc : chain n (a+s) j x W) : chain (elapsed a n) s j x w := by
  induction j generalizing x w W with
  | zero => trivial
  | succ j ih =>
    obtain ⟨v,hv,i,hi,hr,c,hc,tail⟩ := hc
    obtain ⟨u,hu,rfl⟩ := hw.2 v hv
    exact ⟨u,hu,i,hi,(elapsed_ring h (hw.1 u hu).1).mpr hr,c,hc,ih (moved_open _ _ _) tail⟩

lemma hit_resume (hn : good n) (a m : Time) :
    Hit (elapsed a n) (bitsFrom a n M) 0 m y x z k ↔ Hit n M a (a+m) y x z k := by
  have p : passage (elapsed a n) (marks (bitsFrom a n M)) 0 m x y = ((z:ℤ) : WithBot ℤ) ↔
      passage n (marks M) a (a+m) x y = ((z:ℤ) : WithBot ℤ) := by
    have e : weightsAt (elapsed a n) (marks (bitsFrom a n M)) 0 m x y =
        weightsAt n (marks M) a (a+m) x y := by
      ext q
      have := exists_congr fun cs => (resume_routes hn a (marks M)).2 (initialWindow m) y cs x q
      simp only [initialWindow, add_zero] at this
      exact this
    rw [passage_coe (elapsed_good hn a) (zero_le : (0:Time) ≤ m), passage_coe hn le_self_add, e]
  have hw : moved a (Ioc 0 m) (Ioc a (a+m)) := by
    simpa only [add_zero] using moved_closed a 0 m
  refine and_congr p (not_congr ⟨fun h => ?_,fun h => ?_⟩)
  · simpa only [add_zero] using elapsed_chain hn.1 hw h
  · exact chain_resume hn.1 hw (by simpa only [add_zero] using h)

lemma chain_translate (d : ℤ) {w : Set Time} {j : ℕ} :
    chain (shift d n) s j x w ↔ chain n s j (x+d) w := by
  induction j generalizing x w with
  | zero => exact Iff.rfl
  | succ j ih =>
    refine exists_congr fun u => and_congr_right fun _ => exists_congr fun i =>
      and_congr_right fun _ => and_congr ?_ (exists_congr fun c => and_congr_right fun _ => ?_)
    · rw [show x + d - i = x - i + d by ring]; exact Iff.rfl
    · rw [ih, show x + d - i + c = x - i + c + d by ring]

lemma hit_translate (hn : good n) (d : ℤ) (hd : good (shift d n)) (hst : s ≤ t) :
    Hit (shift d n) (M ∘ bitShift d) s t y x z k ↔ Hit n M s t (y+d) (x+d) z k := by
  refine and_congr ?_ (not_congr (chain_translate d))
  let v : Cell.Window := ⟨(s,t),hst⟩
  have a := exact_probe (b := shiftMarks d (marks M)) (w := v) (x := x) (y := y) (q := (z:ℤ)) hd
  have c := exact_probe (b := marks M) (w := v) (x := x+d) (y := y+d) (q := (z:ℤ)) hn
  have p₁ := probe_shift (b := marks M) (w := v) (x := x) (y := y) (q := (z:ℤ)) hn d
  have p₂ := probe_shift (b := marks M) (w := v) (x := x) (y := y) (q := (z:ℤ)+1) hn d
  exact a.symm.trans ((and_congr p₁ (not_congr p₂)).trans c)

/-! ### The path of a block -/

lemma hit_trace (hn : good n) (hst : s ≤ t) (h : Hit n M s t y x z k) :
    ∃ cs, Route n (marks M) s y (Ioc s t) cs x z ∧
      ∀ v ∈ seen y (Ring.Lift.visits y cs), |v - y| ≤ 4*(k:ℤ) := by
  obtain ⟨cs,hr⟩ := ((passage_coe hn hst).1 h.1).1
  exact ⟨cs,hr,route_near hr h.2⟩

theorem block_trace (hn : good n) (hst : s ≤ t) (h : fieldOf n M ∈ blockTest s t y x z k) :
    ∃ V, traceLine n M s (Ioc s t) y x z V ∧ ∀ v ∈ V, |v - y| ≤ 4*(k:ℤ) := by
  obtain ⟨cs,hr,hv⟩ := hit_trace hn hst ((blockTest_iff hn hst).1 h)
  exact ⟨_,⟨cs,hr,rfl⟩,hv⟩

/-! ### The reflected block -/

def mirror (φ : ClockField) : ClockField := fun p => φ (-p.1,p.2)

lemma mirror_field (n : Counts) (M : Bits) :
    fieldOf (reflectCounts n) (reflectBits M) = mirror (fieldOf n M) := rfl

/-- The block from y to x read on the reflected clocks. -/
def mirrorTest (s t : Time) (y x : ℤ) (z k : ℕ) : Set ClockField :=
  mirror ⁻¹' blockTest s t (-y) (-x) z k

lemma mirrorTest_local (s t : Time) (y x : ℤ) (z k : ℕ) :
    IsLocal (blockBox s t y k) (mirrorTest s t y x z k) := by
  obtain ⟨D,hD,e⟩ := blockTest_local s t (-y) (-x) z k
  let f : (Observation → ℕ) → Observation → ℕ := fun u o => u ((-o.1.1,o.1.2),o.2)
  have hf : Measurable f := Measurable.of_eval fun o => measurable_pi_apply _
  refine ⟨f ⁻¹' D,hf hD,?_⟩
  rw [mirrorTest, e, ← preimage_comp, ← preimage_comp]
  congr 1
  funext φ o
  obtain ⟨⟨i,c⟩,a,b⟩ := o
  have hA : blockBox s t (-y) k (i,c) = blockBox s t y k (-i,c) := by
    ext v
    simp only [blockBox, sitesOf, Finset.mem_Icc, mem_ofPred_eq]
    refine and_congr_left fun _ => ?_
    constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith
  by_cases h : a ≤ b ∧ Ioc a b ⊆ blockBox s t y k (-i,c)
  · have h' : a ≤ b ∧ Ioc a b ⊆ blockBox s t (-y) k (i,c) := by rw [hA]; exact h
    simp only [comp_apply, region, f, mirror, h, h', and_self, ite_true]
  · have h' : ¬ (a ≤ b ∧ Ioc a b ⊆ blockBox s t (-y) k (i,c)) := by rw [hA]; exact h
    simp only [comp_apply, region, f, mirror, h, h', ite_false]

lemma seen_neg (y v : ℤ) (cs : List ℤ) :
    v ∈ seen y (Ring.Lift.visits y (cs.map Neg.neg)) ↔
      -v ∈ seen (-y) (Ring.Lift.visits (-y) cs) := by
  induction cs generalizing y with
  | nil => simp [seen, Ring.Lift.visits]
  | cons c cs ih =>
    rw [List.map_cons, Ring.Lift.visits, Ring.Lift.visits, seen_cons, seen_cons, mem_insert_iff,
      mem_insert_iff, ih, neg_inj, show -(y + -c) = -y + c by ring]

theorem mirror_trace (hn : good (reflectCounts n)) (hst : s ≤ t)
    (h : fieldOf n M ∈ mirrorTest s t y x z k) :
    ∃ V, traceLine n M s (Ioc s t) y x z V ∧ ∀ v ∈ V, |v - y| ≤ 4*(k:ℤ) := by
  have h' : fieldOf (reflectCounts n) (reflectBits M) ∈ blockTest s t (-y) (-x) z k := h
  obtain ⟨cs,hr,hv⟩ := hit_trace hn hst ((blockTest_iff hn hst).1 h')
  have hr' := reflect_route hr
  rw [reflectCounts_twice, reflectBits_twice, neg_neg, neg_neg] at hr'
  refine ⟨_,⟨_,hr',rfl⟩,fun v hv' => ?_⟩
  have a := hv _ ((seen_neg y v cs).1 hv')
  rwa [show -v - -y = -(v - y) by ring, abs_neg] at a

/-! ### The chance -/

universe u

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Bits} {α : unitInterval}

lemma field_law {Ω' : Type*} [MeasurableSpace Ω'] {Q : Measure Ω'} [IsProbabilityMeasure Q]
    {N' : Ω' → Counts} {B' : Ω' → Bits} (h : MarkedClocks α P N B) (g : MarkedClocks α Q N' B') :
    IdentDistrib (fun ω => fieldOf (N ω) (B ω)) (fun ω => fieldOf (N' ω) (B' ω)) P Q := by
  have mf : Measurable (fun z : Counts × Bits => fieldOf z.1 z.2) :=
    Measurable.of_eval fun p => (stream_measurable p.2).eval
  exact (input_law h g).comp mf

/-- The chance of a block of m units with displacement x and reward z. -/
def chance (P : Measure Ω) (N : Ω → Counts) (B : Ω → Bits) (m : Time) (x : ℤ) (z k : ℕ) : ℝ :=
  P.real {ω | fieldOf (N ω) (B ω) ∈ blockTest 0 m 0 x z k}

lemma chance_same {Ω' : Type*} [MeasurableSpace Ω'] {Q : Measure Ω'} [IsProbabilityMeasure Q]
    {N' : Ω' → Counts} {B' : Ω' → Bits} (h : MarkedClocks α P N B) (g : MarkedClocks α Q N' B')
    (m : Time) (x : ℤ) (z k : ℕ) : chance P N B m x z k = chance Q N' B' m x z k :=
  congrArg ENNReal.toReal
    ((field_law h g).measure_mem_eq (blockTest_local 0 m 0 x z k).measurableSet)

theorem block_chance (h : MarkedClocks α P N B) (s m : Time) (y x : ℤ) (z k : ℕ) :
    P.real {ω | fieldOf (N ω) (B ω) ∈ blockTest s (s+m) y (y+x) z k} = chance P N B m x z k := by
  have space : P {ω | fieldOf (N ω) (B ω) ∈ blockTest 0 m y (y+x) z k} =
      P {ω | fieldOf (N ω) (B ω) ∈ blockTest 0 m 0 x z k} := by
    have hs := shifted_inputs h y
    refine Eq.trans (measure_congr (Filter.eventuallyEqSet_iff.2 ?_))
      ((field_law hs h).measure_mem_eq (blockTest_local 0 m 0 x z k).measurableSet)
    filter_upwards [search_event h.1, search_event hs.1] with ω h₁ h₂
    change fieldOf (N ω) (B ω) ∈ _ ↔
      fieldOf (shift y (N ω)) (B ω ∘ bitShift y) ∈ blockTest 0 m 0 x z k
    have h0 : (0:Time) ≤ m := zero_le
    rw [blockTest_iff h₁.1 h0, blockTest_iff h₂.1 h0,
      hit_translate h₁.1 y h₂.1 h0, zero_add, add_comm x y]
  have time : P {ω | fieldOf (N ω) (B ω) ∈ blockTest s (s+m) y (y+x) z k} =
      P {ω | fieldOf (N ω) (B ω) ∈ blockTest 0 m y (y+x) z k} := by
    have r := ((freshRegions α Ω P N B h).2.2 fun _ => s).2.2.2
    refine Eq.trans (measure_congr (Filter.eventuallyEqSet_iff.2 ?_))
      (r.measure_mem_eq (blockTest_local 0 m y (y+x) z k).measurableSet)
    filter_upwards [search_event h.1] with ω h₁
    have e : restart (fun _ => s) (fieldOf (N ω) (B ω)) =
        fieldOf (elapsed s (N ω)) (bitsFrom s (N ω) (B ω)) := by
      funext p τ
      exact (field_elapsed h₁.1.1 (B ω) s p τ).symm
    change fieldOf (N ω) (B ω) ∈ blockTest s (s+m) y (y+x) z k ↔
      restart (fun _ => s) (fieldOf (N ω) (B ω)) ∈ blockTest 0 m y (y+x) z k
    rw [e, blockTest_iff h₁.1 le_self_add, blockTest_iff (elapsed_good h₁.1 s) (zero_le : (0:Time) ≤ m),
      hit_resume h₁.1]
  exact congrArg ENNReal.toReal (time.trans space)

theorem mirror_chance (h : MarkedClocks α P N B) (s m : Time) (y x : ℤ) (z k : ℕ) :
    P.real {ω | fieldOf (N ω) (B ω) ∈ mirrorTest s (s+m) (y+x) y z k} = chance P N B m x z k := by
  have hr := reflect_inputs h
  have e : -y = -(y+x) + x := by ring
  have a := block_chance hr s m (-(y+x)) x z k
  rw [← e] at a
  exact a.trans (chance_same hr h m x z k)

end Return

end TetrominoDeposition.Cell
