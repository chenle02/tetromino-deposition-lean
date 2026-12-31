/-
Le Chen. T:sh-order, I11c. Closed thresholds, including atoms in the score. Book, Chapter 20.
Adapts Shells.Transfers.LimitScore and ScoreLimit.
-/
module

public import TetrominoDeposition.Sh.UprightAddition.Trim
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal

namespace TetrominoDeposition.Sh.A3

open Shells
open Cell (AxisZ)
open Shells.Variables (Scales)
open Shells.Common (Segment)

open Interior
variable {A : Payment}
/-- A finite union of translates of the integers has a gap immediately
below any prescribed score. Include zero when choosing the lower cut. -/
private lemma limit_gap {S : Set ℝ} (hS : S.Finite) {x : ℝ} (hx : 0 < x) :
    ∃ z : ℝ, 0 < z ∧ z < x ∧
      ∀ c ∈ S, ∀ m : ℤ, z ≤ (m : ℝ)-c → x ≤ (m : ℝ)-c := by
  let f := fun c : ℝ => ((⌈x+c⌉ - 1 : ℤ) : ℝ) - c
  have hf (c : ℝ) : f c < x :=
    sub_lt_iff_lt_add.mpr (Int.lt_ceil.mp (by omega : ⌈x+c⌉ - 1 < ⌈x+c⌉))
  have hs := (hS.image f).insert 0
  obtain ⟨u,hu,hm⟩ := hs.toFinset.exists_max_image id
    ⟨0,hs.mem_toFinset.mpr (mem_insert _ _)⟩
  have h0 : 0 ≤ u := hm 0 (hs.mem_toFinset.mpr (mem_insert _ _))
  have hux : u < x := by
    rcases hs.mem_toFinset.mp hu with he|⟨c,_,rfl⟩
    · exact he.symm ▸ hx
    · exact hf c
  obtain ⟨z,hz,hzx⟩ := exists_between hux
  refine ⟨z,h0.trans_lt hz,hzx,fun c hc m h => le_of_not_gt fun hlt => ?_⟩
  have hm' : m < ⌈x+c⌉ := Int.lt_ceil.mpr (sub_lt_iff_lt_add.mp hlt)
  have hm'' : m ≤ ⌈x+c⌉ - 1 := by omega
  have he : (m : ℝ)-c ≤ f c := sub_le_sub (Int.cast_le.mpr hm'') le_rfl
  have hu' : f c ≤ u := hm _ (hs.mem_toFinset.mpr (.inr ⟨c,hc,rfl⟩))
  exact hz.not_ge (h.trans (he.trans hu'))

/-- Use quarter units before taking the gap. The endpoint times of a
trimmed segment lie among the finitely many launches in its box. -/
lemma success_closed {v a b r x y : ℝ} {X : AxisZ} (hv : 0 ≤ v)
    (hx : 0 < x) (hX : RegularAxis X)
    (h : ∀ z : ℝ, 0 < z → z < x → ∃ p, High A v a b r z y X p) :
    ∃ p, High A v a b r x y X p := by
  obtain ⟨S,hS,hc⟩ := Transfers.limit_durations hX (4*v) a b r y
  obtain ⟨z,hz,hzx,hg⟩ := limit_gap hS (show 0 < 4*x by positivity)
  obtain ⟨p,hp⟩ := h (z/4) (by positivity) (by linarith only [hzx])
  obtain ⟨q,hq,ht,_⟩ := trim_success hv (by positivity) hp
  have hd := hc (hq.cell (4*v)) ht
  obtain ⟨hvalid,ha,hb,hw,hs⟩ := hq
  refine ⟨q,hvalid,ha,hb,hw,?_⟩
  unfold score at hs ⊢
  have he := hg _ hd (A.total q) (by linarith only [hs])
  linarith only [he]

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {μ : Measure AxisZ} {f : Ω → AxisZ} {v a b r x y : ℝ} {B : Set AxisZ}

lemma success_mono {w : ℝ} {X : AxisZ} {p : History} (h : w ≤ x)
    (hp : High A v a b r x y X p) : High A v a b r w y X p :=
  ⟨hp.1,hp.2.1,hp.2.2.1,hp.2.2.2.1,h.trans hp.2.2.2.2⟩

private lemma square_limit (h : GridData P f μ) (hb : MeasurableSet B)
    {D : ℕ → Set AxisZ} (hd : ∀ n, MeasurableSet (D n))
    (ha : ∀ X, RegularAxis X → Antitone (fun n => X ∈ D n))
    (hl : ∀ X, RegularAxis X → (∀ n, X ∈ D n) → X ∈ B)
    (b : ℝ≥0∞) (hbound : ∀ n, b ≤ (μ (D n))^2) : b ≤ (μ B)^2 := by
  have := h.probability
  let E (n : ℕ) := Prod.map f f ⁻¹' (D n ×ˢ D n)
  have hp := h.pres.prod h.pres
  have he (n) : MeasurableSet (E n) := ((hd n).prod (hd n)).preimage hp.measurable
  have hr : ∀ᵐ ω ∂P.prod P, RegularAxis (f ω.1) ∧ RegularAxis (f ω.2) :=
    (Measure.quasiMeasurePreserving_fst.ae h.reg).and
      (Measure.quasiMeasurePreserving_snd.ae h.reg)
  have hm : ∀ᵐ ω ∂P.prod P, Antitone (fun n => ω ∈ E n) := by
    filter_upwards [hr] with ω hw i j hij hj
    exact ⟨ha _ hw.1 hij hj.1,ha _ hw.2 hij hj.2⟩
  calc
    b ≤ ⨅ n, (P.prod P) (E n) := by
      refine le_iInf fun n => ?_
      rw [hp.measure_preimage ((hd n).prod (hd n)).nullMeasurableSet,Measure.prod_prod,← sq]
      exact hbound n
    _ = (P.prod P) (⋂ n, E n) := (measure_iInter_of_ae_antitone (s := E) hm
      (fun n => (he n).nullMeasurableSet) ⟨0,measure_ne_top _ _⟩).symm
    _ ≤ (P.prod P) (Prod.map f f ⁻¹' (B ×ˢ B)) := by
      apply measure_mono_ae
      filter_upwards [hr] with ω hw hω
      exact ⟨hl _ hw.1 (fun n => (mem_iInter.mp hω n).1),hl _ hw.2 (fun n => (mem_iInter.mp hω n).2)⟩
    _ = (μ B)^2 := by
      rw [hp.measure_preimage (hb.prod hb).nullMeasurableSet,Measure.prod_prod,sq]

lemma score_limit (h : GridData P f μ) (hv : 0 ≤ v) (hx : 0 < x)
    (hb : Reads (fun X => ∃ p, High A v a b r x y X p) B)
    (b₀ : ℝ≥0∞)
    (hm : ∀ w : ℝ, 0 < w → w < x →
      ∃ D, Reads (fun X => ∃ p, High A v a b r w y X p) D ∧ b₀ ≤ (μ D)^2) :
    b₀ ≤ (μ B)^2 := by
  obtain ⟨u,hu,hi,ht⟩ := exists_seq_strictMono_tendsto' hx
  choose D hd hbound using fun n => hm (u n) (hi n).1 (hi n).2
  refine square_limit h hb.1 (D := D) (fun n => (hd n).1) ?_ ?_ b₀ hbound
  · intro X hX i j hij hj
    obtain ⟨p,hp⟩ := ((hd j).2 _ hX).mp hj
    exact ((hd i).2 _ hX).mpr ⟨p,success_mono (hu.monotone hij) hp⟩
  · intro X hX hD
    refine (hb.2 _ hX).mpr (success_closed hv hx hX ?_)
    intro z _ hz
    obtain ⟨n,hn⟩ := (ht.eventually (lt_mem_nhds hz)).exists
    obtain ⟨p,hp⟩ := ((hd n).2 _ hX).mp (hD n)
    exact ⟨p,success_mono (le_of_lt hn) hp⟩

end TetrominoDeposition.Sh.A3
