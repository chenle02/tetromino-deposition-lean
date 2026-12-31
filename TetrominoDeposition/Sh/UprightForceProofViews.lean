/-
Le Chen. T:sh-order, I10f. Canonical panel tests, including both endpoint times. Book,
Chapters 16 and 20.
-/
module

public import TetrominoDeposition.Sh.UprightForceProofFaces
public import TetrominoDeposition.Sh.UprightTiltedProofTest

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Classical

namespace TetrominoDeposition.Sh.Upright.Forcing

open Graphical (Counts Time Clocks regular good)
open Shells Shells.Variables
open Cell (AxisZ)

open Anchor (axis)
open Repetition (copies negative_path quiet lift_snd)
open LocalBox (candidates candidates_meas candidates_iff)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {e : Time} {a b : Layer} {s v r : ℝ} {I J A B : Set ℤ}

def Links (a s v r : ℝ) (I I' J : Set ℤ) (X : AxisZ) : Prop :=
  ∀ i ∈ I, ∀ j ∈ I', ∃ p, Interior.InBand (before a) (before (a+s)) J X p ∧
    p.start = i ∧ p.finish = j ∧ cost v p ≤ r

def Loses (a s v r : ℝ) (I : Set ℤ) (X : AxisZ) : Prop :=
  ∀ p, Diameter.panel a s X p → p.start ∈ I → r < cost v p

lemma loss_test (hn : Clocks P N) (v r : ℝ) (a b : Layer) (I : Set ℤ) :
    NullMeasurableSet {ω | boxLoss v r a b I univ (N ω)} P :=
  ((candidates_meas v r a b I univ univ).compl.preimage hn.1).nullMeasurableSet.congr
    ((Graphical.regular_ae hn).mono fun _ h => LocalBox.loss_iff h)

lemma gain_test (hn : Clocks P N) (v r : ℝ) (a b : Layer) (I J : Set ℤ) :
    NullMeasurableSet {ω | boxGain v r a b I J (N ω)} P :=
  ((LocalBox.gain_meas v r a b I J).preimage hn.1).nullMeasurableSet.congr
    ((Graphical.regular_ae hn).mono fun _ h => LocalBox.gain_iff h)

lemma return_test (hn : Clocks P N) (v r : ℝ) (a b : Layer) (i : ℤ) :
    NullMeasurableSet {ω | connect v (N ω) a b i i r} P := by
  refine ((candidates_meas v r a b {i} {i} univ).preimage hn.1).nullMeasurableSet.congr ?_
  filter_upwards [Graphical.regular_ae hn] with ω hω
  rw [mem_preimage,candidates_iff hω]
  exact ⟨fun ⟨p,hp,h₁,h₂,h₃,_⟩ => ⟨p,hp,h₁,h₂,h₃⟩,
    fun ⟨p,hp,h₁,h₂,h₃⟩ => ⟨p,hp,h₁,h₂,h₃,fun _ _ => mem_univ _⟩⟩

lemma passage_on (hn : Clocks P N) (hab : panel e 1 s a b) (hs : 0 < s) :
    ∀ᵐ w ∂P.prod P, ∀ v r A B J, Passage v r a b A B J (axis (N w.2)) ↔
      Passage v r (before (-((e:ℝ)+s))) (before (-((e:ℝ)+s)+s)) A B J (copies N w) := by
  have hu : -((e:ℝ)+s)+s ≤ 0 := by linarith [NNReal.coe_nonneg e]
  have ht : -((e:ℝ)+s) ≤ 0 := by linarith
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae (quiet hn ht),
    Measure.quasiMeasurePreserving_snd.ae (quiet hn hu)] with w hq hq' v r A B J
  have he : (axis (N w.2)).2 = (copies N w).2 := rfl
  refine (canonical hab.1.1 hab.1.2.1 hab.1.2.2.1 (by simpa using hab.2.1)
    (by rw [hab.2.2];ring) hq hq').trans ?_
  exact ⟨fun ⟨p,hp,h⟩ => ⟨p,negative_path he hu hp,h⟩,
    fun ⟨p,hp,h⟩ => ⟨p,negative_path he.symm hu hp,h⟩⟩

lemma loss_prob (hn : Clocks P N) (hab : panel e 1 s a b) (hs : 0 < s) :
    P.real {ω | boxLoss v r a b I univ (N ω)} =
      (P.prod P).real {w | Loses (-((e:ℝ)+s)) s v r I (copies N w)} := by
  rw [← lift_snd]
  apply measureReal_congr
  filter_upwards [passage_on hn hab hs] with w hw
  have h := hw v r I univ univ
  constructor
  · intro H p hp hi
    by_contra! hc
    obtain ⟨q,hq,hj,_,hj',hc'⟩ := h.mpr ⟨p,hp,hi,mem_univ _,fun _ _ => mem_univ _,hc⟩
    exact (H _ hq hj hj').not_ge hc'
  · intro H p hp hi hc
    by_contra! hh
    obtain ⟨q,hq,hj,_,_,hc'⟩ := h.mp ⟨p,hp,hi,mem_univ _,hc,hh⟩
    exact (H _ hq hj).not_ge hc'

lemma gain_prob (hn : Clocks P N) (hab : panel e 1 s a b) (hs : 0 < s) :
    P.real {ω | boxGain v r a b I J (N ω)} =
      (P.prod P).real {w | Links (-((e:ℝ)+s)) s v (-r) I I J (copies N w)} := by
  rw [← lift_snd]
  apply measureReal_congr
  filter_upwards [passage_on hn hab hs] with w hw
  constructor
  · intro H i hi j hj
    obtain ⟨p,hp,h₁,h₂,c,b⟩ := H i hi j hj
    obtain ⟨q,hq,l,u,c',b'⟩ := (hw v (-r) {i} {j} J).mp ⟨p,hp,h₁,h₂,c,b⟩
    exact ⟨q,⟨hq,c'⟩,l,u,b'⟩
  · intro H i hi j hj
    obtain ⟨p,hp,h₁,h₂,b⟩ := H i hi j hj
    obtain ⟨q,hq,l,u,c',b'⟩ := (hw v (-r) {i} {j} J).mpr ⟨p,hp.1,h₁,h₂,hp.2,b⟩
    exact ⟨q,hq,l,u,c',b'⟩

lemma return_prob (hn : Clocks P N) (hab : panel e 1 s a b) (hs : 0 < s) (i : ℤ) :
    P.real {ω | connect v (N ω) a b i i r} =
      (P.prod P).real {w | Links (-((e:ℝ)+s)) s v r {i} {i} univ (copies N w)} := by
  have he : {ω | connect v (N ω) a b i i r} =
      {ω | boxGain v (-r) a b {i} univ (N ω)} := by
    ext ω
    simp only [mem_ofPred_eq,connect,boxGain,neg_neg,mem_singleton_iff,forall_eq]
    exact ⟨fun ⟨p,hp,l,u,h⟩ => ⟨p,hp,l,u,fun _ _ => mem_univ _,h⟩,
      fun ⟨p,hp,l,u,_,h⟩ => ⟨p,hp,l,u,h⟩⟩
  rw [he,gain_prob hn hab hs,neg_neg]

end TetrominoDeposition.Sh.Upright.Forcing
