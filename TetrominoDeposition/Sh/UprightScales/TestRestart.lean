/-
Le Chen. I4a, following SQ1 Q4b. Penalized crossings and restart, Chapter 20. Adapted for
the anchor field from this project's Ages modules, FirstOn, FirstHigh, GridTest, BoxTail,
ReadGuard, ReadGrid, GuardPenaltyStep, GuardPenaltyFirst, GuardPenalty, RealPartition,
RestartSeries, RestartStop, SafeTail, GridLimit. Adapted from Sh/Scales/TestRestart.lean for
the upright bar (move reward 3/4).
-/
module

public import TetrominoDeposition.Sh.UprightScales.TestField
public import TetrominoDeposition.Sh.UprightScales.TestGrid
public import TetrominoDeposition.Ages.SafeTail
public import TetrominoDeposition.Ages.GridLimit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Sh.UprightScales.Path

open Graphical Cell

universe v

namespace Diagram

open Ages.Diagram (firstOn firstOn_sum firstOn_cover firstOn_disjoint GridStep suffixGrid suffixGrid_bounds gridTail gridTail_bounds
  gridTail_card_lt zero_mem_gridTail mem_gridTail gridTail_step gridStep_prev
  shiftBase shiftBox shiftBox_cover shiftBox_diameter shiftBase_bounds
  shiftBox_penalty guard_cost crossSum crossSum_pos suffixGrid_mono cross_series stop_sum)

section

variable {Ω : Type*} {G : Finset ℝ}

variable [MeasurableSpace Ω] {A : G → Set Ω}

lemma firstOn_reads {X : Diagram Ω} {Y : Ω → AnchorField}
    (p : G) (h : ∀ q ≤ p, X.Reads Y (A q)) : X.Reads Y (firstOn A p) := by
  have he : firstOn A p = A p ∩ (⋃ q : {q : G // q < p}, A q.val)ᶜ := by
    ext ω
    simp [firstOn]
  rw [he]
  exact (h p le_rfl).inter (reads_iUnion (S := fun q : {q : G // q < p} => A q.val)
    fun q => h q.val q.property.le).compl

end

section

variable {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω} {Y : Ω → AnchorField}
  {e p : ℝ} {G : Finset ℝ}

def hitFrom (X : Diagram Ω) (e w V B : ℝ) (F : Finset ℤ) (p : ℝ) (x : ℤ) : Set Ω :=
  {ω | ∃ y ∈ F, ∃ b, X.HasScore (e-p) p w x y ω b ∧ B < b - p*V}

lemma highAt_reads (hs : X.Sees Y (e-p) p) (hk : X.KernelInput) (hp : p ∈ Icc 0 e)
    (w V B : ℝ) (F : Finset ℤ) : X.Reads Y (X.highAt e w V B F p) := by
  unfold highAt
  refine reads_bex fun y _ => hs.score hk (sub_nonneg.mpr hp.2) hp.1 w y
    (fun b => B < b - p*V) ?_
  exact fun _ _ h h' => h'.trans_le (sub_le_sub h le_rfl)

lemma hitFrom_reads (hs : X.Sees Y (e-p) p) (hk : X.KernelInput) (hp : p ∈ Icc 0 e)
    (w V B : ℝ) (F : Finset ℤ) (x : ℤ) : X.Reads Y (X.hitFrom e w V B F p x) := by
  unfold hitFrom
  exact reads_bex fun y _ => hs.test hk (sub_nonneg.mpr hp.2) hp.1 w x y (fun b => B < b - p*V)

/-- At the cut e-p the future contains every shorter suffix in the grid. -/
lemma firstHigh_reads (h : LineInput.{v}) (hk : X.KernelInput)
    (hg : ∀ p ∈ G, p ∈ Icc 0 e) (w V B : ℝ) (F : Finset ℤ) (p : G) :
    X.Reads (X.future (e-p)) (firstOn (fun q : G => X.highAt e w V B F q) p) := by
  refine firstOn_reads p fun q hq => ?_
  have ht := sub_nonneg.mpr (hg p p.property).2
  have hle : e - (p:ℝ) ≤ e - (q:ℝ) := sub_le_sub le_rfl hq
  exact highAt_reads (X.future_sees h hk ht hle q) hk (hg q q.property) w V B F

end

section

variable {Ω : Type*} [MeasurableSpace Ω] {X : Diagram Ω}

variable (X)

def crossAt (e u l ξ B : ℝ) (F : Finset ℤ) (p : ℝ) : Set Ω :=
  X.highAt e (u+l) (X.speed u+l*ξ) (5*B) F p ∪
  X.highAt e (u-l) (X.speed u-l*ξ) (5*B) F p

def guarded (e u l ξ B : ℝ) (G : Finset ℝ) (y : ℤ) (ω : Ω) : Prop :=
  X.Guard e (u+l) (X.speed u+l*ξ) B G y ω ∧
  X.Guard e (u-l) (X.speed u-l*ξ) B G y ω

def safeExcess (e u l ξ B z : ℝ) (G : Finset ℝ) (F : Finset ℤ) : Set Ω :=
  {ω | ∃ p ∈ G, ∃ y ∈ F, X.guarded e u l ξ B G y ω ∧
    ∃ x q, X.HasScore (e-p) p u x y ω q ∧
      z*B < q - p*X.speed u + l/2 * |(x:ℝ) - y - ξ*p|}

def GridBound (u r l ξ B ε : ℝ) : Prop :=
  ∀ e : ℝ, ∀ G : Finset ℝ, (∀ p ∈ G, p ∈ Icc 0 e) → (∀ p ∈ G, p ≤ r) →
    ∀ F : Finset ℤ, (∀ i ∈ F, ∀ j ∈ F, (i:ℝ) - j ≤ B/l) →
      X.law.real (⋃ p : G, X.crossAt e u l ξ B F p) ≤ ε

end

section

variable {Ω : Type*} [MeasurableSpace Ω] {X : Diagram Ω}

variable (X)

def boxEvent (e u l ξ B z r : ℝ) (F : Finset ℤ) : Set Ω :=
  {ω | ∃ p ∈ Icc 0 r, ∃ y ∈ F, ∃ x q, X.HasScore (e-p) p u x y ω q ∧
    z*B < q - p*X.speed u + l/2 * |(x:ℝ) - y - ξ*p|}

def BoxTail (u r l ξ B : ℝ) : Prop :=
  ∀ e s : ℝ, s ∈ Icc 0 r → s ≤ e → ∀ z : ℝ,
    ∀ F : Finset ℤ, (∀ i ∈ F, ∀ j ∈ F, (i:ℝ) - j ≤ B/l) →
      X.law.real (X.boxEvent e u l ξ B z s F) ≤ Real.exp 6 * Real.exp (-z)

def lowAt (e u B : ℝ) (y : ℤ) (p : ℝ) : Set Ω :=
  {ω | X.score (e-p) p u y ω - p*X.speed u < -B}

def LowBound (u r B : ℝ) : Prop :=
  ∀ e s : ℝ, s ∈ Icc 0 r → s ≤ e → ∀ G : Finset ℝ, (∀ p ∈ G, p ∈ Icc 0 s) →
    ∀ y : ℤ, X.law.real (⋃ p : G, X.lowAt e u B y p) ≤ 1/4

end

section

variable {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω} {e : ℝ} {G : Finset ℝ}

lemma guard_reads (h : LineInput.{v}) (hk : X.KernelInput) (hg : ∀ p ∈ G, p ∈ Icc 0 e)
    (w V B : ℝ) (y : ℤ) : X.Reads (X.past e) {ω | X.Guard e w V B G y ω} := by
  let fail := {ω | ∃ s : G, ∃ t : {t : G // GridStep G s t}, ∃ z x : ℤ,
    (∃ b, X.HasScore (e-s) s w z y ω b ∧ True) ∧
    (∃ c, X.HasScore (e-t.val) (t.val-s) w x z ω c ∧ B < c - (t.val-s)*V)}
  have he : {ω | X.Guard e w V B G y ω} = failᶜ := by
    ext ω
    constructor
    · rintro hω ⟨s,t,z,x,⟨b,hb,_⟩,c,hc,hlt⟩
      exact hlt.not_ge (hω s t.val t.property z b hb x c hc)
    · intro hω s t hst z b hb x c hc
      exact le_of_not_gt fun hlt => hω
        ⟨⟨s,hst.left⟩,⟨⟨t,hst.right⟩,hst⟩,z,x,⟨b,hb,trivial⟩,c,hc,hlt⟩
  rw [he]
  apply Reads.compl
  unfold fail
  refine reads_exists fun s => reads_exists fun t => reads_exists fun z => reads_exists fun x => ?_
  have hs := hg s s.property
  have ht := hg t.val t.val.property
  have ha := X.past_sees h (sub_nonneg.mpr hs.2) hs.1 (sub_add_cancel e (s:ℝ)).le
  have hb := X.past_sees h (sub_nonneg.mpr ht.2) (sub_nonneg.mpr t.property.le)
    (show e - (t.val:ℝ) + (t.val-s) ≤ e by linarith only [hs.1])
  exact (ha.test hk (sub_nonneg.mpr hs.2) hs.1 w z y (fun _ => True)).inter
    (hb.test hk (sub_nonneg.mpr ht.2) (sub_nonneg.mpr t.property.le) w x z
      (fun c => B < c - (t.val-s)*V))

end

section

variable {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω} {e : ℝ} {G : Finset ℝ}

lemma safeExcess_reads (h : LineInput.{v}) (hk : X.KernelInput)
    (hg : ∀ p ∈ G, p ∈ Icc 0 e) (u l ξ B z : ℝ) (F : Finset ℤ) :
    X.Reads (X.past e) (X.safeExcess e u l ξ B z G F) := by
  unfold safeExcess
  refine reads_bex fun p hp => reads_bex fun y _ => ?_
  have hguard : X.Reads (X.past e) {ω | X.guarded e u l ξ B G y ω} :=
    (guard_reads h hk hg (u+l) (X.speed u+l*ξ) B y).inter
      (guard_reads h hk hg (u-l) (X.speed u-l*ξ) B y)
  have ht := hg p hp
  have hs := X.past_sees h (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel e p).le
  rw [ofPred_and]
  refine hguard.inter (reads_exists fun x => ?_)
  exact hs.test hk (sub_nonneg.mpr ht.2) ht.1 u x y
    (fun q => z*B < q - p*X.speed u + l/2 * |(x:ℝ) - y - ξ*p|)

lemma firstCross_reads (h : LineInput.{v}) (hk : X.KernelInput)
    (hg : ∀ p ∈ G, p ∈ Icc 0 e) (u l ξ B : ℝ) (F : Finset ℤ) (p : G) :
    X.Reads (X.future (e-p)) (firstOn (fun q : G => X.crossAt e u l ξ B F q) p) := by
  refine firstOn_reads p fun q hq => ?_
  have ht := sub_nonneg.mpr (hg p p.property).2
  have hle : e - (p:ℝ) ≤ e - (q:ℝ) := sub_le_sub le_rfl hq
  have hs := X.future_sees h hk ht hle q
  have he := hg q q.property
  exact (highAt_reads hs hk he (u+l) (X.speed u+l*ξ) (5*B) F).union
    (highAt_reads hs hk he (u-l) (X.speed u-l*ξ) (5*B) F)

end

section

variable {Ω : Type*} [MeasurableSpace Ω] {X : Diagram Ω} {ω : Ω}
  {e p s t u l ξ B w V b : ℝ} {x y : ℤ} {G : Finset ℝ} {F : Finset ℤ}

lemma score_instant (hn : good (X.N ω)) (hd : exactDepth (X.N ω)) (a w : ℝ) (y : ℤ) :
    X.score a 0 w y ω = 0 := by
  obtain ⟨x,k,hk,he⟩ := score_winner hn hd a 0 w y
  have hh : (X.slab a 0).val.2 = (X.slab a 0).val.1 := by
    simp [slab,moveWindow,initialWindow,physical]
  unfold slabWeight at hk
  rw [hh,best_instant hn] at hk
  split at hk
  · next h =>
    rw [← WithBot.coe_zero,WithBot.coe_inj] at hk
    simpa only [h,← hk,sub_self,mul_zero,add_zero] using he
  · simp at hk

lemma crossAt_pos (hn : good (X.N ω)) (hd : exactDepth (X.N ω))
    (hB : 0 < B) (hp : 0 ≤ p) (hc : ω ∈ X.crossAt e u l ξ B F p) : 0 < p := by
  rcases hp.eq_or_lt with rfl | h
  · rcases hc with ⟨y,_,hy⟩ | ⟨y,_,hy⟩ <;>
      rw [score_instant hn hd,zero_mul,sub_zero] at hy <;> linarith only [hy,hB]
  · exact h

/-- A step whose preceding centred score is below the threshold can only
exceed it by the amount allowed by the guard. -/
lemma Guard.step (hg : X.Guard e w V B G y ω) (hn : good (X.N ω)) (hd : exactDepth (X.N ω))
    (hG : ∀ q ∈ G, q ∈ Icc 0 e) (hst : GridStep G s t)
    (hs : X.score (e-s) s w y ω - s*V ≤ 5*B) :
    X.score (e-t) t w y ω - t*V ≤ 6*B := by
  obtain ⟨x,hw⟩ := score_winner hn hd (e-t) t w y
  obtain ⟨z,c,b,hc,hb,he⟩ := hw.split_suffix hn (hG s hst.left).1 hst.le (hG t hst.right).2
  linarith only [he,hs,hb.le_score hn hd,hg s t hst z b hb x c hc]

lemma guarded.inherit (hg : X.guarded e u l ξ B G y ω) (hn : good (X.N ω))
    (hG : ∀ q ∈ G, q ∈ Icc 0 e) (hp : p ∈ G) (hb : X.HasScore (e-p) p u x y ω b) :
    X.guarded (e-p) u l ξ B (gridTail G p) x ω :=
  ⟨hg.1.inherit hn (hG p hp) (hb.add_tilt l) (gridTail_bounds hG p) (gridTail_step G p),
    hg.2.inherit hn (hG p hp) (hb.sub_tilt l) (gridTail_bounds hG p) (gridTail_step G p)⟩

end

section

variable {Ω : Type*} [MeasurableSpace Ω] {X : Diagram Ω} {ω : Ω}
  {e p u l ξ B b z M : ℝ} {x y : ℤ} {G : Finset ℝ} {F : Finset ℤ}

lemma not_crossAt_bounds (hc : ω ∉ X.crossAt e u l ξ B F p) (hy : y ∈ F) :
    X.score (e-p) p (u+l) y ω - p*(X.speed u+l*ξ) ≤ 5*B ∧
    X.score (e-p) p (u-l) y ω - p*(X.speed u-l*ξ) ≤ 5*B :=
  ⟨le_of_not_gt fun h => hc (.inl ⟨y,hy,h⟩),le_of_not_gt fun h => hc (.inr ⟨y,hy,h⟩)⟩

lemma HasScore.cross_penalty (h : X.HasScore (e-p) p u x y ω b)
    (hn : good (X.N ω)) (hd : exactDepth (X.N ω))
    (hplus : X.score (e-p) p (u+l) y ω - p*(X.speed u+l*ξ) ≤ M)
    (hminus : X.score (e-p) p (u-l) y ω - p*(X.speed u-l*ξ) ≤ M) :
    b - p*X.speed u + l*|(x : ℝ)-y-ξ*p| ≤ M :=
  (h.penalty hn hd l (X.speed u) ξ).trans
    (max_le (by linarith only [hplus]) (by linarith only [hminus]))

/-- A path with large excess forces some crossing no later than its duration.
The site that triggered the first crossing may be different from y. -/
lemma first_cross_of_excess (hn : good (X.N ω)) (hd : exactDepth (X.N ω))
    (hl : 0 < l) (hB : 0 < B) (hz : 6 < z) (hG : ∀ q ∈ G, q ∈ Icc 0 e)
    (hp : p ∈ G) (hy : y ∈ F) (hb : X.HasScore (e-p) p u x y ω b)
    (h : z*B < b - p*X.speed u + l/2 * |(x : ℝ)-y-ξ*p|) :
    ∃ t : G, ω ∈ firstOn (fun s : G => X.crossAt e u l ξ B F s) t ∧
      0 < (t : ℝ) ∧ (t : ℝ) ≤ p := by
  have hc : ω ∈ X.crossAt e u l ξ B F p := by
    by_contra hno
    obtain ⟨h₁,h₂⟩ := not_crossAt_bounds hno hy
    have h₃ := hb.cross_penalty hn hd h₁ h₂
    have hzB := mul_lt_mul_of_pos_right hz hB
    have hpos := mul_nonneg hl.le (abs_nonneg ((x : ℝ)-y-ξ*p))
    linarith only [h,h₃,hzB,hB,hpos]
  let A := fun s : G => X.crossAt e u l ξ B F s
  have hu : ω ∈ ⋃ s, firstOn A s := by
    rw [firstOn_cover]
    exact mem_iUnion.mpr ⟨⟨p,hp⟩,hc⟩
  obtain ⟨t,ht⟩ := mem_iUnion.mp hu
  exact ⟨t,ht,crossAt_pos hn hd hB (hG t t.property).1 ht.1,
    le_of_not_gt fun hlt => ht.2 ⟨p,hp⟩ hlt hc⟩

lemma first_cross_penalty (hn : good (X.N ω)) (hd : exactDepth (X.N ω))
    (hG : ∀ q ∈ G, q ∈ Icc 0 e) (h₀ : 0 ∈ G) {t : G}
    (ht : ω ∈ firstOn (fun s : G => X.crossAt e u l ξ B F s) t) (hpos : 0 < (t : ℝ))
    (hy : y ∈ F) (hg : X.guarded e u l ξ B G y ω)
    (hb : X.HasScore (e-t) t u x y ω b) :
    b - t*X.speed u + l*|(x : ℝ)-y-ξ*t| ≤ 6*B := by
  obtain ⟨s,hst,hstep⟩ := gridStep_prev h₀ t.property hpos
  have hno : ω ∉ X.crossAt e u l ξ B F s := ht.2 ⟨s,hstep.left⟩ hst
  obtain ⟨h₁,h₂⟩ := not_crossAt_bounds hno hy
  exact hb.cross_penalty hn hd (hg.1.step hn hd hG hstep h₁) (hg.2.step hn hd hG hstep h₂)

end

section

variable {Ω : Type*} [MeasurableSpace Ω] {X : Diagram Ω} {ω : Ω}
  {e u l ξ B z : ℝ} {G : Finset ℝ} {F : Finset ℤ}

/-- Follow the original excess witness up to the first crossing anywhere
in the box. Its remaining leg is guarded on the translated tail grid. -/
lemma safeExcess_split (hn : good (X.N ω)) (hd : exactDepth (X.N ω))
    (hl : 0 < l) (hB : 0 < B) (hz : 6 < z) (hG : ∀ q ∈ G, q ∈ Icc 0 e)
    (h₀ : 0 ∈ G) (hF : ∀ i ∈ F, ∀ j ∈ F, (i : ℝ)-j ≤ B/l)
    (h : ω ∈ X.safeExcess e u l ξ B z G F) :
    ∃ p : G, ω ∈ firstOn (fun t : G => X.crossAt e u l ξ B F t) p ∧
      0 < (p : ℝ) ∧ ∃ j : ℤ, ω ∈ X.safeExcess (e-p) u l ξ B (z-7+|(j : ℝ)|/2)
        (gridTail G p) (shiftBox F (B/l) (ξ*p) j) := by
  obtain ⟨q,hq,y,hy,hguard,i,c,hc,he⟩ := h
  obtain ⟨p,hp,hpos,hpq⟩ := first_cross_of_excess hn hd hl hB hz hG hq hy hc he
  obtain ⟨x,a,b,ha,hb,hsum⟩ := hc.split_suffix hn hpos.le hpq (hG q hq).2
  have hpen := first_cross_penalty hn hd hG h₀ hp hpos hy hguard hb
  obtain ⟨j,hx⟩ := shiftBox_cover F (div_pos hB hl) (ξ*p) x
  have htail : q-(p : ℝ) ∈ gridTail G p :=
    mem_gridTail.mpr ⟨sub_nonneg.mpr hpq,by rwa [add_sub_cancel]⟩
  have hnext := hguard.inherit hn hG p.property hb
  rw [hsum] at he
  refine ⟨p,hp,hpos,j,q-p,htail,x,hx,hnext,i,a,?_,guard_cost hl hB hF hy hx hpen he⟩
  rwa [show e-(p : ℝ)-(q-p) = e-q by ring]

end

section

variable {Ω : Type*} [MeasurableSpace Ω] {X : Diagram Ω}

open Cell

variable {ι : Type*} [Countable ι] {P : Measure Ω} [IsFiniteMeasure P] {A : ι → Set Ω}

lemma real_partition (hd : Pairwise (Disjoint on A)) (hm : ∀ i, NullMeasurableSet (A i) P) :
    HasSum (fun i => P.real (A i)) (P.real (⋃ i, A i)) := by
  have he := measure_iUnion₀ (fun i j h => (hd h).aedisjoint) hm
  have ht : ∑' i, P (A i) ≠ ⊤ := he ▸ measure_ne_top _ _
  have hs := ENNReal.summable_toReal ht
  unfold Measure.real
  rw [he,ENNReal.tsum_toReal_eq (fun i => measure_ne_top P (A i))]
  exact hs.hasSum

lemma real_cover {D : Set Ω} {b : ι → ℝ} {B : ℝ}
    (hd : ∀ᵐ ω ∂P, ω ∈ D → ∃ i, ω ∈ A i)
    (ha : ∀ i, P.real (A i) ≤ b i) (hb : HasSum b B) : P.real D ≤ B := by
  have hs := Summable.of_nonneg_of_le (fun _ => measureReal_nonneg) ha hb.summable
  have he : ∑' i, P (A i) ≠ ⊤ :=
    by
      have h := ENNReal.ofReal_tsum_of_nonneg (fun _ => measureReal_nonneg) hs
      simp only [ofReal_measureReal (measure_ne_top P _)] at h
      rw [← h]
      exact ENNReal.ofReal_ne_top
  refine le_trans (b := ∑' i, P.real (A i)) ?_ ((hs.tsum_le_tsum ha hb.summable).trans hb.tsum_eq.le)
  unfold Measure.real
  rw [← ENNReal.tsum_toReal_eq (fun i => measure_ne_top P (A i))]
  refine ENNReal.toReal_mono he (le_trans (measure_mono_ae ?_) (measure_iUnion_le A))
  filter_upwards [hd] with ω h hω
  exact mem_iUnion.mpr (h hω)

lemma reads_disjointed {Y : Ω → AnchorField} {D : ℕ → Set Ω}
    (h : ∀ i, X.Reads Y (D i)) (n : ℕ) : X.Reads Y (disjointed D n) := by
  rw [disjointed_eq_inter_compl]
  refine (h n).inter ?_
  have hm := reads_iUnion (S := fun j : Set.Iio n => D j) (fun j => h j)
  rw [show (⋂ j < n, (D j)ᶜ) = (⋃ j : Set.Iio n, D j)ᶜ by ext; simp]
  exact hm.compl

end

section

variable {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω}

variable {e z M : ℝ} {A D : Set Ω} {S : ℤ → Set Ω}

lemma restart_series (h : LineInput.{v}) (ha : X.Reads (X.future e) A)
    (hs : ∀ i, X.Reads (X.past e) (S i))
    (hd : ∀ᵐ ω ∂X.law, ω ∈ A → ω ∈ D → ∃ i, ω ∈ S i)
    (hM : 0 ≤ M)
    (hi : ∀ i, X.law.real (S i) ≤ M * Real.exp (-(z-7+|(i:ℝ)|/2))) :
    X.law.real (A ∩ D) ≤
      (M * Real.exp (-z) * Real.exp 7 * crossSum 1) * X.law.real A := by
  have hx := (X.clock_cut h e).2.2
  obtain ⟨ht,hb⟩ := cross_series hM (fun _ => measureReal_nonneg) hi
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hb measureReal_nonneg)
  refine real_cover (A := fun i => S i ∩ A) ?_ ?_ (ht.hasSum.mul_right (X.law.real A))
  · filter_upwards [hd] with ω hω h'
    obtain ⟨i,hi'⟩ := hω h'.1 h'.2
    exact ⟨i,hi',h'.1⟩
  · exact fun i => ((hs i).indep ha hx).le

lemma trivial_exp_bound (X : Diagram Ω) (hz : z ≤ 6) (D : Set Ω) :
    X.law.real D ≤ Real.exp 6 * Real.exp (-z) := by
  rw [← Real.exp_add]
  refine (measureReal_mono (subset_univ D)).trans ?_
  rw [probReal_univ,Real.one_le_exp_iff,← sub_eq_add_neg]
  exact sub_nonneg.mpr hz

end

section

variable {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω}

variable {G : Finset ℝ} {A : G → Set Ω} {D : Set Ω} {S : G → ℤ → Set Ω} {e z ε : ℝ}

lemma restart_stop (h : LineInput.{v}) (ha : ∀ p : G, X.Reads (X.future (e-p)) (firstOn A p))
    (hs : ∀ (p : G) i, X.Reads (X.past (e-p)) (S p i))
    (hd : ∀ᵐ ω ∂X.law, ω ∈ D →
      ∃ p, ω ∈ firstOn A p ∧ 0 < (p:ℝ) ∧ ∃ i, ω ∈ S p i)
    (hi : ∀ p : G, 0 < (p:ℝ) → ∀ i, X.law.real (S p i) ≤
      Real.exp 6 * Real.exp (-(z-7+|(i:ℝ)|/2)))
    (hb : X.law.real (⋃ p, A p) ≤ ε)
    (hc : ε * Real.exp 7 * crossSum 1 ≤ 1) :
    X.law.real D ≤ Real.exp 6 * Real.exp (-z) := by
  let M := Real.exp 6 * Real.exp (-z) * Real.exp 7 * crossSum 1
  have hm (p : G) := (ha p).nullSet (X.clock_cut h _).2.1
  have hM : 0 ≤ M := mul_nonneg (by positivity) (crossSum_pos zero_lt_one).le
  have hn : M * ε ≤ Real.exp 6 * Real.exp (-z) := by
    have he : M * ε = Real.exp 6 * Real.exp (-z) * (ε * Real.exp 7 * crossSum 1) := by
      unfold M
      ring
    rw [he]
    exact mul_le_of_le_one_right (by positivity) hc
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left hb hM).trans hn)
  refine stop_sum hm ?_ ?_
  · filter_upwards [hd] with ω hω hD
    obtain ⟨p,hp,_⟩ := hω hD
    exact ⟨p,hp⟩
  intro p
  have aux : ∀ᵐ ω ∂X.law, ω ∈ firstOn A p → ω ∈ D →
      0 < (p:ℝ) ∧ ∃ i, ω ∈ S p i := by
    filter_upwards [hd] with ω hω hp hD
    obtain ⟨q,hq,hq'⟩ := hω hD
    have he : p = q := by
      by_contra hn
      exact Set.disjoint_left.mp (firstOn_disjoint A hn) hp hq
    rwa [he]
  by_cases hp : 0 < (p:ℝ)
  · exact restart_series h (ha p) (hs p)
      (aux.mono fun _ hh h₁ h₂ => (hh h₁ h₂).2) (Real.exp_pos _).le (hi p hp)
  have he : firstOn A p ∩ D =ᵐ[X.law] ∅ := by
    filter_upwards [aux] with ω hh
    exact iff_of_false (fun hω => hp (hh hω.1 hω.2).1) (notMem_empty _)
  rw [measureReal_def,measure_congr he,measure_empty,ENNReal.toReal_zero]
  exact mul_nonneg hM measureReal_nonneg

end

section

variable {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω}

variable {r u l ξ B ε : ℝ}

lemma safe_tail (h : LineInput.{v}) (hk : X.KernelInput)
    (hg : X.GridBound u r l ξ B ε) (hc : ε * Real.exp 7 * crossSum 1 ≤ 1)
    (hl : 0 < l) (hB : 0 < B) {e : ℝ} {G : Finset ℝ} {F : Finset ℤ}
    (hG : ∀ p ∈ G, p ∈ Icc 0 e)
    (hr : ∀ p ∈ G, p ≤ r) (h₀ : 0 ∈ G)
    (hF : ∀ i ∈ F, ∀ j ∈ F, (i:ℝ)-j ≤ B/l) (z : ℝ) :
    X.law.real (X.safeExcess e u l ξ B z G F) ≤ Real.exp 6 * Real.exp (-z) := by
  rcases le_or_gt z 6 with hz | hz
  · exact X.trivial_exp_bound hz _
  let S := fun (p : G) (j : ℤ) => X.safeExcess (e-p) u l ξ B (z-7+|(j:ℝ)|/2)
    (gridTail G p) (shiftBox F (B/l) (ξ*p) j)
  have hs (p : G) (i : ℤ) : X.Reads (X.past (e-p)) (S p i) :=
    safeExcess_reads h hk (gridTail_bounds hG p) _ _ _ _ _ _
  refine restart_stop h (firstCross_reads h hk hG u l ξ B F) hs ?_ ?_
    (hg e G hG hr F hF) hc
  · filter_upwards [hk.1] with ω hω
    exact safeExcess_split hω.1 hω.2 hl hB hz hG h₀ hF
  intro p hp i
  have hr' (s) (hs : s ∈ gridTail G p) : s ≤ r := by
    have ht := hr _ (mem_gridTail.mp hs).2
    linarith only [ht,hp]
  exact safe_tail h hk hg hc hl hB (gridTail_bounds hG p)
    hr' (zero_mem_gridTail.mpr p.property) (shiftBox_diameter F (B/l) (ξ*p) i) (z-7+|(i:ℝ)|/2)
termination_by G.card
decreasing_by exact gridTail_card_lt h₀ hp

end

section

variable {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω}
  {e r u l ξ B z C : ℝ} {F : Finset ℤ}

/-- The tests need not be increasing. Use the increasing events that
every test from index n onwards succeeds. -/
lemma reads_eventual_bound {Y : Ω → AnchorField} {A : ℕ → Set Ω} {E : Set Ω}
    (ha : ∀ n, X.Reads Y (A n)) (hb : ∀ n, X.law.real (A n) ≤ C)
    (hs : ∀ n, A n ⊆ E) (he : ∀ᵐ ω ∂X.law, ω ∈ E → ∀ᶠ n in atTop, ω ∈ A n) :
    X.Reads Y E ∧ X.law.real E ≤ C := by
  let D (n : ℕ) := {ω | ∀ m ≥ n, ω ∈ A m}
  have hd : Monotone D := fun _ _ h _ hω m hm => hω m (h.trans hm)
  have hd' (n : ℕ) : D n ⊆ A n := fun _ hω => hω n le_rfl
  have hi : E ≤ᵐ[X.law] ⋃ n, D n := by
    filter_upwards [he] with ω hω h
    exact mem_iUnion.mpr (eventually_atTop.mp (hω h))
  constructor
  · refine (reads_iUnion ha).congr ?_
    filter_upwards [hi] with ω hω
    constructor
    · intro h
      obtain ⟨n,hn⟩ := mem_iUnion.mp (hω h)
      exact mem_iUnion.mpr ⟨n,hd' n hn⟩
    · exact fun h => iUnion_subset hs h
  · refine le_trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hi)) ?_
    have ht := (ENNReal.tendsto_toReal (measure_ne_top X.law _)).comp
      (tendsto_measure_iUnion_atTop (μ := X.law) hd)
    exact le_of_tendsto ht (Eventually.of_forall fun n => (measureReal_mono (hd' n)).trans (hb n))

lemma grid_limit (h : LineInput.{v}) (hk : X.KernelInput) (hr : 0 ≤ r) (hre : r ≤ e)
    (hp : |u+l| ≤ 2) (hm : |u-l| ≤ 2) (hB : 4 ≤ B)
    (hb : ∀ n, X.law.real (X.safeExcess e u l ξ B z (suffixGrid r n) F) ≤ C) :
    X.law.real {ω | ∃ p ∈ Icc 0 r, ∃ y ∈ F, ∃ x q, X.HasScore (e-p) p u x y ω q ∧
      z*B < q - p*X.speed u + l/2 * |(x:ℝ) - y - ξ*p|} ≤ C := by
  have hg (n : ℕ) : ∀ p ∈ suffixGrid r n, p ∈ Icc 0 e := by
    intro p hmem
    have ht := suffixGrid_bounds hr hmem
    exact ⟨ht.1,ht.2.trans hre⟩
  refine (reads_eventual_bound (fun n => safeExcess_reads h hk (hg n) u l ξ B z F)
    hb ?_ ?_).2
  · rintro n ω ⟨p,hp',y,hy,_,he⟩
    exact ⟨p,suffixGrid_bounds hr hp',y,hy,he⟩
  filter_upwards [hk.1] with ω hω he
  obtain ⟨k,p,hp',y,hy,hex⟩ :=
    (suffix_excess_grid hω.1 hr hre F u (X.speed u) (l/2) ξ (z*B)).mp he
  filter_upwards [eventually_ge_atTop k,
    guard_eventually hω.1 hr hre F (X.speed u+l*ξ) hp hB,
    guard_eventually hω.1 hr hre F (X.speed u-l*ξ) hm hB] with n hn h₁ h₂
  exact ⟨p,suffixGrid_mono r hn hp',y,hy,⟨h₁ y hy,h₂ y hy⟩,hex⟩

end

end Diagram

end TetrominoDeposition.Sh.UprightScales.Path
