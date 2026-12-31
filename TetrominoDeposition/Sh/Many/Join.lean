/-
Le Chen. P:sh-chord A2, Chapter 20, prescribed sites and many terminals. Adapted from
Cell/PrescribedShift, DeliverySite and JoinAtCut. The delivery test uses the priced endpoint
values from Sh/Track/Cut.
-/
module

public import TetrominoDeposition.Sh.ManyTarget
public import TetrominoDeposition.Sh.Track.Closure
public import TetrominoDeposition.Sh.Run.Closure
public import TetrominoDeposition.Cell.PrescribedClosure

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Sh.Link.Many

open Graphical Cell Cell.Chord

open scoped ENNReal Topology

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {M : Ω → Marks} {μ : Measure Mark} {H : TailParameters}
  {n : Counts} {b : Marks} {t u l s d : Time} {x y z : ℤ}
  {v : ℝ → ℝ} {a w h X p e E c D q r m b₀ ν g T V B C L : ℝ}

def rawMiss (N : Ω → Counts) (M : Ω → Marks) (t s : Time) (x y : ℤ) (c : ℝ) : Set Ω :=
  {ω | ¬ ∃ k ∈ weightsAt (N ω) (M ω) t (t+s) x y, c ≤ (k:ℝ)}

omit [MeasurableSpace Ω] in
lemma as_raw (N : Ω → Counts) (M : Ω → Marks) (m : ℝ) (t s : Time) (x y : ℤ) (c : ℝ) :
    tiltMissed N M m t s x y c = rawMiss N M t s x y (c-m*((x:ℝ)-y)) := by
  ext ω
  simp only [tiltMissed,rawMiss,mem_ofPred_eq,sub_le_iff_le_add]

lemma raw_failure (hc : Inputs μ P N M)
    (t d : Time) (x y : ℤ) (c : ℝ) :
    (resumeAt t ∘ recordOf N M) ⁻¹' (connectsAt d x y c)ᶜ =ᵐ[P]
      rawMiss N M t d x y c := by
  filter_upwards [search_event hc.1] with ω hn
  exact not_congr (connects_after hn.1 (M ω) t d x y c)

lemma shift (hc : Inputs μ P N M)
    (t d : Time) (x y : ℤ) (c : ℝ) :
    NullMeasurableSet (rawMiss N M t d x y c) P ∧
      P.real (rawMiss N M t d x y c) = P.real (markMissed N M d x y c) := by
  have he := raw_failure hc t d x y c
  have hm := (connects_meas d x y c).compl
  refine ⟨((((resume_meas t).comp (record_meas hc)) hm).nullMeasurableSet.congr he),?_⟩
  rw [← measureReal_congr he]
  refine Eq.trans (congrArg ENNReal.toReal ((cut_inputs hc t).2.measure_mem_eq hm))
    (measureReal_congr ?_)
  filter_upwards [search_event hc.1] with ω hn
  exact not_congr (connects_iff hn.1 (M ω) d x y c)

lemma delivery (hc : Inputs μ P N M) (ht : t ≤ s) (A : ℤ → Prop)
    (V : ℤ → ℝ) (y : ℤ) (c : ℝ) :
    ∃ J : Ω → ℤ, IndepFun J (atCut t ∘ recordOf N M) P ∧ Measurable J ∧
      ∀ᵐ ω ∂P, delivers (N ω) (M ω) t s y A V c → A (J ω) ∧
        ∃ k ∈ weightsAt (N ω) (M ω) t s (J ω) y, c ≤ (k:ℝ) + V (J ω) := by
  let Q := fun z : ℤ => {r : Catalogue | A z} ∩ connectsAt (s-t) z y (c-V z)
  have hQ (z : ℤ) : MeasurableSet (Q z) := (test_const (A z)).inter (connects_meas _ _ _ _)
  obtain ⟨F,hF,hf⟩ := choose_test_site Q hQ
  let R := resumeAt t ∘ recordOf N M
  refine ⟨F ∘ R,(cut_inputs hc t).1.symm.comp hF measurable_id,
    hF.comp ((resume_meas t).comp (record_meas hc)),?_⟩
  filter_upwards [search_event hc.1] with ω hω
  have eq (z : ℤ) : R ω ∈ Q z ↔ A z ∧
      ∃ k ∈ weightsAt (N ω) (M ω) t s z y, c ≤ (k:ℝ)+V z := by
    simp only [Q,mem_inter_iff,mem_ofPred_eq,R,comp_apply,recordOf,connects_after hω.1,
      add_tsub_cancel_of_le ht,sub_le_iff_le_add]
  rintro ⟨z,hz⟩
  exact (eq _).mp (hf (R ω) ⟨z,(eq z).mpr hz⟩)

lemma glue (hc : Inputs μ P N M) (ht : t ≤ s) (A : ℤ → Prop)
    (U : ℤ → ℝ) (x y : ℤ) (c C : ℝ) (hD : 0 ≤ D)
    (hfirst : P.real (Run.failed N M t s A U y c) ≤ B)
    (hlast : ∀ z, A z → P.real (markMissed N M t x z (U z-C)) ≤ D) :
    P.real (markMissed N M s x y (c-C)) ≤ B+D := by
  obtain ⟨J,hi,hm,hJ⟩ := delivery hc ht A U y c
  simp only [Run.as_failed] at hlast ⊢
  refine Run.extend hc zero_le ht (G:=A) (U:=fun z => U z-C)
    hi hm hD hlast hfirst ?_
  filter_upwards [hJ] with ω hj h
  obtain ⟨hz,k,hk,hk'⟩ := hj (not_not.mp h)
  exact ⟨hz,k,hk,by linarith only [hk']⟩

/-- MarkTracking contributes the 52 e loss. The remaining connection
contributes at most 2 e, with the two centre terms cancelling at z. -/
lemma track [IsProbabilityMeasure μ] (hc : Inputs μ P N M) (ha : 0 < chordClock μ)
    (hH : H.Valid) (hr : H.τ+H.ε ≤ 1) (hp : 1/8 ≤ piecePower H) (hq : 8 ≤ q)
    (hk : H.K ∈ markUsable P N M m H a q)
    (hw : |w| < a) (he : 0 < e) (hE : 0 ≤ E)
    (hl : tiltLoss (centred (velocity P N M) m) a s ((x:ℝ)-y) w ≤ E)
    (j : ℕ) (hj : 1000 ≤ (trackTime s j:ℝ)) (hD : 0 ≤ D) :
    let v := centred (velocity P N M) m
    let t := trackTime s j
    (∀ z, atBudget v a w e E s x t z →
      P.real (markMissed N M t x z (remainingValue v a e s x t z-2*e-m*((x:ℝ)-z))) ≤ D) →
    P.real (markMissed N M s x y (bestValue v a s ((x:ℝ)-y)-54*e-m*((x:ℝ)-y))) ≤
      4000*(pieceBound H v a w s e E)^q + D := by
  intro v t hlast
  have hs : 0 < (s:ℝ) := lt_of_lt_of_le (by linarith : 0 < (trackTime s j:ℝ)) (track_le s j)
  let A := atBudget v a w e E s x t
  let U := remainingValue v a e s x
  have h := (markTracking μ ha Ω P N M hc m H hH hr hp a q hq hk s w e E x y hw he hE hl j hj).2
  have hfirst : Run.failed N M t s A (Track.priced m (U t)) y (U s y+m*y) =
      {ω | ¬ tiltDelivers (N ω) (M ω) m t s y A (U t) (U s y)} := by
    ext ω
    exact (not_congr (Track.price_iff (N ω) (M ω) m t s y A (U t) (U s y))).symm
  have eq : bestValue v a s ((x:ℝ)-y)-54*e-m*((x:ℝ)-y) = U s y+m*y-(2*e+m*x) := by
    unfold U remainingValue pieceTolerance
    rw [div_self hs.ne',Real.one_rpow]
    ring
  rw [eq]
  refine glue hc (track_le s j) A (Track.priced m (U t)) x y _ _ hD ?_ ?_
  · rw [hfirst]
    exact h
  intro z hz
  rw [show Track.priced m (U t) z - (2*e+m*x) = U t z-2*e-m*((x:ℝ)-z) by
    unfold Track.priced; ring]
  exact hlast z hz

end TetrominoDeposition.Sh.Link.Many
