/-
Le Chen. T:sh-order, I10j, P:sh-bar-count V.3. Book, Chapters 16 and 20. Coding the two
faces and either side of each launch, including endpoint launches.
-/
module

public import TetrominoDeposition.Sh.UprightBandsProofTimes

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells.Interior.BarBand

open Cell (AxisZ)

open Diameter (LayerRead Region layer_after layer_before)
open Graphical (test_const)

/-- A missing threshold denotes the lower or upper face. With a threshold,
the flag distinguishes two different layers of the same launch. -/
abbrev Node := Option ℚ × Bool

namespace Node

def instant (s : Node) (a b : ℝ) (J : Set ℤ) (X : AxisZ) :=
  match s.1 with
  | none => if s.2 then b else a
  | some q => latest a b J q X

def layer (s : Node) (a b : ℝ) (J : Set ℤ) (X : AxisZ) :=
  if s.2 then after (s.instant a b J X) else before (s.instant a b J X)

def present (s : Node) (a b : ℝ) (J : Set ℤ) (X : AxisZ) : Prop :=
  match s.1 with
  | none => True
  | some q => latest a b J q X ∈ times a b J X

lemma measurable (s : Node) (a b : ℝ) (J : Set ℤ) : Measurable (s.instant a b J) := by
  rcases s with ⟨(_|q),f⟩
  · exact measurable_const
  · exact latest_meas a b J q

lemma layerRead (s : Node) (a b : ℝ) (J : Set ℤ) : LayerRead (s.layer a b J) := by
  unfold layer
  split
  · exact layer_after (s.measurable a b J)
  · exact layer_before (s.measurable a b J)

lemma present_meas (s : Node) (a b : ℝ) (J : Set ℤ) :
    MeasurableSet {X | s.present a b J X} := by
  rcases s with ⟨(_|q),f⟩
  · exact test_const True
  · exact times_meas (latest_meas a b J q) a b J

variable {X Y : AxisZ} {a b : ℝ} {J : Set ℤ} {i : ℤ} {c : Layer}

lemma instant_eq (s : Node) (he : times a b J X = times a b J Y) :
    s.instant a b J X = s.instant a b J Y := by
  simp only [instant,latest,he]

lemma layer_eq (s : Node) (he : times a b J X = times a b J Y) :
    s.layer a b J X = s.layer a b J Y := by
  rw [layer,layer,s.instant_eq he]

lemma present_eq (s : Node) (he : times a b J X = times a b J Y) :
    s.present a b J X = s.present a b J Y := by
  simp only [present,latest,he]

lemma vertex (s : Node) (hx : RegularAxis X) (hi : i ∈ J) (hs : s.present a b J X) :
    Vertex a b J X (s.layer a b J X) i := by
  refine ⟨hi,?_⟩
  rcases s with ⟨(_|q),f⟩
  · cases f
    · exact .inl rfl
    · exact .inr (.inl rfl)
  · obtain ⟨ht,z,hz,e,he⟩ := (times_iff hx).mp (show latest a b J q X ∈ times a b J X from hs)
    refine .inr (.inr ⟨_,ht,z,hz,e,he,?_⟩)
    cases f
    · exact .inl rfl
    · exact .inr rfl

lemma of_vertex (hx : RegularAxis X) (hJ : J.Finite) (h : Vertex a b J X c i) :
    ∃ s : Node, s.present a b J X ∧ s.layer a b J X = c := by
  rcases h.2 with rfl|rfl|⟨t,ht,z,hz,e,he,hc⟩
  · exact ⟨(none,false),trivial,rfl⟩
  · exact ⟨(none,true),trivial,rfl⟩
  · have hm := (times_iff hx).mpr ⟨ht,z,hz,e,he⟩
    obtain ⟨q,hq⟩ := latest_exists hx hJ hm
    have hp : latest a b J q X ∈ times a b J X := hq.symm ▸ hm
    rcases hc with rfl|rfl
    · exact ⟨(some q,false),hp,congrArg before hq⟩
    · exact ⟨(some q,true),hp,congrArg after hq⟩

end Node

end TetrominoDeposition.Shells.Interior.BarBand
