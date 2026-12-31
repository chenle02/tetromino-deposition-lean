/-
Le Chen. One pathwise support for all shells, radii, copies, and finite exchange words. Book,
Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Variables.NoFaces
public import TetrominoDeposition.Shells.Variables.Threshold

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells.Variables

open Cell (AxisZ Copies RecordZ stored)
open Graphical (Counts)

def Sound (H : ℝ → ℝ) (D : ℝ) (z : Copies) : Prop :=
  ∀ L i, RegularAxis (side i (assign H D L z)) ∧ ∀ I, Clear I (side i (assign H D L z))

def support (H : ℝ → ℝ) (E : Tests) (D : ℝ) : Set Copies :=
  {z | Sound H D z ∧ Pass H D E z}

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {α : unitInterval} {N : Ω → Counts} {B : Ω → Cell.Bits}

lemma sample_law (h : MarkedClocks α P N B) :
    MeasurePreserving (sampled (stored N B)) ((P.prod P).prod (P.prod P))
      (pairLaw (P.map (stored N B))) := by
  have hs : MeasurePreserving (stored N B) P (P.map (stored N B)) :=
    ⟨Cell.stored_meas h,rfl⟩
  exact (hs.prod hs).prod (hs.prod hs)

lemma sample_trace (h : MarkedClocks α P N B) :
    ∀ᵐ w ∂(P.prod P).prod (P.prod P), Smooth (sampled (stored N B) w) := by
  have ht : ∀ᵐ w ∂P, Trace (stored N B w) :=
    (Graphical.regular_ae h.1).mono fun w hw => trace_store hw (B w)
  have hh : ∀ᵐ w ∂P.prod P, Trace (stored N B w.1) ∧ Trace (stored N B w.2) :=
    (Measure.quasiMeasurePreserving_fst.ae ht).and (Measure.quasiMeasurePreserving_snd.ae ht)
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hh,
    Measure.quasiMeasurePreserving_snd.ae hh] with w ha hb
  intro i b
  cases i <;> cases b
  · exact hb.2
  · exact hb.1
  · exact ha.2
  · exact ha.1

lemma sound_ae (h : MarkedClocks α P N B) (H : ℝ → ℝ) (D : ℝ) :
    ∀ᵐ w ∂(P.prod P).prod (P.prod P), Sound H D (sampled (stored N B) w) := by
  have := Cell.stored_prob h
  let Q := P.map (stored N B)
  unfold Sound
  refine ae_all_iff.mpr fun L => ae_all_iff.mpr fun i => ?_
  let f := fun w => side i (assign H D L (sampled (stored N B) w))
  have hl : ∀ᵐ w ∂(P.prod P).prod (P.prod P), ∀ b, HalfSupport (side b (f w)) := by
    refine ae_all_iff.mpr fun b => half_support h
      (f := fun w => side b (f w)) ?_ ?_
    · exact (side_law Q b).comp ((side_law (Q.prod Q) i).comp
        ((Cell.assignment_law h (L.map (cylinder H D))).comp (sample_law h)))
    · exact (sample_trace h).mono fun w hw => smooth_assign hw H D L i b
  exact hl.mono fun w hw => ⟨half_regular hw, clear_all hw⟩

theorem support_ae (h : MarkedClocks α P N B) {S v F ε C m E}
    (he : Supplied (P.map (Cell.stored N B)) S v F ε C m E) (D : ℝ) :
    ∀ᵐ w ∂(P.prod P).prod (P.prod P), sampled (stored N B) w ∈ support S.B E D := by
  filter_upwards [sound_ae h S.B D,(sample_law h).quasiMeasurePreserving.ae (pass_ae h he D)]
    with w h1 h2
  exact ⟨h1,h2⟩

end TetrominoDeposition.Shells.Variables
