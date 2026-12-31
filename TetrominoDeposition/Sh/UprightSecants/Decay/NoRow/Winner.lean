/-
Le Chen. I4b, following SQ1 Q5d(c). Choosing a maximizing site and controlling its
distance. Adapted from this project’s Ages modules, CutCopiesWinner, RecordPairChoice,
GapPinWinner, WinnerTail. Adapted from Sh/Decay/NoRow/Winner.lean for the upright bar (move
reward 3/4).
-/
module

public import TetrominoDeposition.Sh.UprightSecants.Decay.NoRow.Bounds
public import TetrominoDeposition.Ages.TailMoment
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Sh.UprightSecants.Decay.NoRowProof

open Graphical Cell
open Ages (repin)
open Speed (grad)

universe v

namespace Diagram

variable {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω}
  {ν : Measure (Profile ℝ)} {cap : ℝ}

open Ages.Diagram (tail_moments)
variable {Y : Ω → AnchorField} {a p c C l D r t : ℝ}

lemma reads_choose {ι : Type*} [Countable ι] [Nonempty ι] [MeasurableSpace ι]
    {Y : Ω → AnchorField} {A : ι → Set Ω} (ha : ∀ i, X.Reads Y (A i)) :
    ∃ f : AnchorField → ι, Measurable f ∧
      ∀ᵐ ω ∂X.law, (∃ i, ω ∈ A i) → ω ∈ A (f (Y ω)) := by
  classical
  choose U hU he using ha
  obtain ⟨g,hg⟩ := exists_surjective_nat ι
  let P := fun (a : AnchorField) (n : ℕ) => a ∈ U (g n) ∨ a ∉ ⋃ i, U i
  have hp (a : AnchorField) : ∃ n, P a n := by
    by_cases h : a ∈ ⋃ i, U i
    · obtain ⟨i,hi⟩ := mem_iUnion.mp h
      obtain ⟨n,rfl⟩ := hg i
      exact ⟨n,.inl hi⟩
    · exact ⟨0,.inr h⟩
  have hm (n : ℕ) : MeasurableSet {a | P a n} :=
    (hU (g n)).union (MeasurableSet.iUnion hU).compl
  let k := fun a => Nat.find (hp a)
  have hk : Measurable k := measurable_find hp hm
  have he' : ∀ᵐ ω ∂X.law, ∀ i, ω ∈ A i ↔ Y ω ∈ U i :=
    ae_all_iff.mpr fun i => he i
  refine ⟨g ∘ k,(measurable_of_countable g).comp hk,?_⟩
  filter_upwards [he'] with ω hω h
  obtain ⟨i,hi⟩ := h
  have hu : Y ω ∈ ⋃ j, U j := mem_iUnion.mpr ⟨i,(hω i).mp hi⟩
  have hP : P (Y ω) (k (Y ω)) := Nat.find_spec (hp (Y ω))
  rcases hP with hmem | hnone
  · exact (hω (g (k (Y ω)))).mpr hmem
  · exact (hnone hu).elim

lemma Sees.score_le (hs : X.Sees Y a p) (hk : X.KernelInput) (ha : 0 ≤ a) (hp : 0 ≤ p)
    (u : ℝ) (y : ℤ) (z : ℝ) :
    X.Reads Y {ω | X.score a p u y ω ≤ z} := by
  have ht := hs.score hk ha hp u y (fun b => z < b) (fun _ _ h h' => h'.trans_le h)
  exact ht.compl.congr (Eventually.of_forall fun ω =>
    (not_lt : (¬ z < X.score a p u y ω) ↔ X.score a p u y ω ≤ z).symm)

lemma Sees.winner (hs : X.Sees Y a p) (hk : X.KernelInput) (ha : 0 ≤ a) (hp : 0 ≤ p)
    (u : ℝ) (y x : ℤ) :
    X.Reads Y {ω | X.HasScore a p u x y ω (X.score a p u y ω)} := by
  let v (k : ℕ) := (k:ℝ)/4 + u*((x:ℝ)-y)
  have ht : X.Reads Y {ω | ∃ k : ℕ,
      X.slabWeight a p x y ω = ↑((k:ℝ)/4) ∧ X.score a p u y ω ≤ v k} :=
    reads_exists fun k => (hs.weight x y k).inter (hs.score_le hk ha hp u y (v k))
  refine ht.congr ?_
  filter_upwards [hk.1] with ω hω
  constructor
  · rintro ⟨k,hk',he⟩
    obtain ⟨cs,_,eq⟩ := ((best_coe hω.1 (X.slab a p).property).mp hk').1
    let j := 3 * cs.length + cs.count 0
    have e : k = (j:ℝ)/4 := by
      rw [eq,reward]
      unfold j
      push_cast
      ring
    exact ⟨j,by rwa [← e],by unfold v; rw [← e]; exact he.le⟩
  · rintro ⟨k,hk',he⟩
    have hx : X.HasScore a p u x y ω (v k) := ⟨(k:ℝ)/4,hk',rfl⟩
    rw [le_antisymm he (hx.le_score hω.1 hω.2)]
    exact hx

/-- The same selection works for all later threshold tests, including ties. -/
lemma Sees.choose_winner (hs : X.Sees Y a p) (hk : X.KernelInput) (ha : 0 ≤ a) (hp : 0 ≤ p)
    (u : ℝ) (y : ℤ) :
    ∃ Z : Ω → ℤ, (∀ᵐ ω ∂X.law, X.HasScore a p u (Z ω) y ω (X.score a p u y ω)) ∧
      ∀ i : ℤ, X.Reads Y {ω | Z ω = i} := by
  obtain ⟨f,hf,hw⟩ := reads_choose (hs.winner hk ha hp u y)
  refine ⟨f ∘ Y,?_,fun i => ⟨_,hf (measurableSet_singleton i),Eventually.of_forall fun _ => Iff.rfl⟩⟩
  filter_upwards [hk.1,hw] with ω hω h
  exact h (score_winner hω.1 hω.2 a p u y)

namespace GapSetup

variable {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω}
  {ν : Measure (Profile ℝ)} {cap t : ℝ}

lemma pin_winner (G : X.GapSetup ν cap) (ht : 1 ≤ t) :
    ∃ Z : Ω → ℤ, Measurable Z ∧
      (∀ᵐ ω ∂X.law, X.HasScore 0 t 0 (Z ω) 0 ω (X.score 0 t 0 0 ω)) ∧
      Integrable (fun ω => |(Z ω:ℝ)|) X.law ∧
      ∀ z : ℝ, 1 ≤ z → X.law.real {ω | G.D*z*X.width t < |(Z ω:ℝ)|}
        ≤ G.D*Real.exp (-G.d*z) := by
  have ht' := zero_le_one.trans ht
  obtain ⟨I,hi,hr⟩ := (X.future_sees G.line G.kernel le_rfl le_rfl t).choose_winner
    G.kernel le_rfl ht' 0 0
  have hm : AEMeasurable I X.law :=
    aemeasurable_to_countable' fun i => (hr i).nullSet (X.clock_cut G.line 0).2.1
  let Z := hm.mk I
  have hZ : Measurable Z := hm.measurable_mk
  have hw : ∀ᵐ ω ∂X.law, X.HasScore 0 t 0 (Z ω) 0 ω (X.score 0 t 0 0 ω) := by
    filter_upwards [hi,hm.ae_eq_mk] with ω hω he
    rw [he] at hω
    exact hω
  have hb (z : ℝ) (hz : 1 ≤ z) :
      X.law.real {ω | G.D*z*X.width t < |(Z ω:ℝ)|} ≤ G.D*Real.exp (-G.d*z) := by
    refine le_trans ?_ (G.stat.1 t ht z hz)
    apply ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
    filter_upwards [hw,G.kernel.1] with ω hω hn h
    obtain ⟨k,hk,he⟩ := hω
    rw [zero_mul,add_zero] at he
    simp only [slabWeight,X.slab_zero,initialWindow] at hk
    obtain ⟨cs,hm'⟩ := ((best_coe hn.1 bot_le).mp hk).1
    have hx := ((wordLaw (3/4) (by constructor <;> norm_num)).2 _ _ _ _ _ _ _ _ hm').1
    rw [zero_add] at hx
    refine ⟨cs,Z ω,?_,cs.length,le_rfl,?_⟩
    · rw [score_zero] at he
      change moves (3/4) (X.N ω) full 0 0 _ cs _ (Upright.field X.N (X.physical t) 0 0 ω)
      rwa [he]
    · rw [List.take_length,← hx]
      exact h
  have hf : Measurable (fun ω => |(Z ω:ℝ)|) :=
    (measurable_of_countable (fun i : ℤ => |(i:ℝ)|)).comp hZ
  refine ⟨Z,hZ,hw,?_,hb⟩
  refine (tail_moments hf.aemeasurable (Eventually.of_forall fun _ => abs_nonneg _)
    G.hd (mul_pos G.hD (G.W_pos ht)) (C := G.D) ?_).1
  intro z hz
  rw [mul_left_comm,← mul_assoc]
  exact hb z hz

end GapSetup

lemma winner_shortfall (h : LineInput.{v}) (ht : X.Tails c C r l D)
    (_hr : 0 ≤ r) (ht' : 1 ≤ t) (y : ℤ) :
    X.law.real {ω | t*D < r*X.speed 0 - X.score 0 r 0 y ω} ≤ C*Real.exp (-c*t) := by
  have hm : MeasurableSet {s : ℝ | t*D < r*X.speed 0 - s} :=
    measurableSet_lt measurable_const (measurable_const.sub measurable_id)
  have he : X.law.real {ω | t*D < r*X.speed 0 - X.score 0 r 0 y ω} =
      X.law.real {ω | t*D < r*X.speed 0 - X.score 0 r 0 0 ω} :=
    congrArg ENNReal.toReal ((X.score_law h 0 r 0 y).measure_mem_eq hm)
  rw [he]
  exact (ht t ht').2

/-- Uniform over ties at a prescribed terminal site. -/
lemma winner_tail (h : LineInput.{v}) (ht : X.Tails c C r l D)
    (hl : 0 < l) (hr : 0 ≤ r) (hD : 0 < D) (ht' : 1 ≤ t) (y : ℤ) :
    X.law.real {ω | ∃ z : ℤ, X.HasScore 0 r 0 z y ω (X.score 0 r 0 y ω) ∧
      (4*t)*(D/l) < |(z:ℝ)-y-0*r|} ≤ 2*C*Real.exp (-c*t) := by
  have hs := winner_shortfall h ht hr ht' y
  have hp := (ht t ht').1 {y} (by
    rintro i (rfl : i = y) j (rfl : j = i)
    rw [sub_self,abs_zero]
    exact (div_pos hD hl).le)
  refine (measureReal_mono ?_).trans
    ((measureReal_union_le _ _).trans ((add_le_add hs hp).trans_eq (by ring)))
  rintro ω ⟨z,hz,hz'⟩
  refine or_iff_not_imp_left.mpr fun hn => ?_
  have hn' : r*X.speed 0 - X.score 0 r 0 y ω ≤ t*D := not_lt.mp hn
  refine ⟨y,rfl,z,_,hz,?_⟩
  rw [zero_mul,sub_zero,← mul_div_assoc] at hz'
  linarith only [hn',(div_lt_iff₀ hl).mp hz']

end Diagram

end TetrominoDeposition.Sh.UprightSecants.Decay.NoRowProof
