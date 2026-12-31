/-
Le Chen. T:sh-order, I13e–g. D3. Pull back a joint success test and keep every
conditional mass. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.UprightCrossings.Translate.Screen

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Set Function Filter
open scoped Classical NNReal ENNReal

namespace TetrominoDeposition.Sh.Upright.Crossing

open Shells
open Cell (AxisZ Tag)
open Shells.Variables (Scales)
open Shells.Diameter (Region)
open Shells.Lines (Clock Datum Adds Agree Change Coupled Allowed)

open Insertion

namespace Strip

variable {μ : Measure AxisZ} {q : Strip} {V : Type} [MeasurableSpace V]
  {ν : Measure V} {read : Reader} {draw : Code → V → Code}
  {ι : Type} {k : ℕ} {m : Motion μ}
  {A : Set ((ι → Clock) × (Fin k → Datum) × V)}

def pass (m : Motion μ) (q : Strip) (read : Reader) (draw : Code → V → Code)
    (A : Set ((ι → Clock) × (Fin k → Datum) × V)) :=
  {w : (ι → Clock) × (Fin k → Datum) × V |
    (∀ i, q.ends (w.1 i)) ∧ (∀ i, q.nonzero read draw (w.1 i) w.2.2) ∧
      (m.group q w.1,w.2) ∈ A}

lemma pass_meas [Fintype ι] (hr : Extraction read) (hq : 0 < q.d*q.r)
    (hm : Measurable (uncurry draw)) (ha : MeasurableSet A) :
    MeasurableSet (pass m q read draw A) :=
  (Graphical.test_forall fun i => (ends_meas q).preimage
    ((measurable_pi_apply i).comp measurable_fst)).inter
    (((nonzero_meas hr hq hm).preimage (measurable_fst.prodMk measurable_snd.snd)).inter
      (ha.preimage ((m.group_meas q).prodMap measurable_id)))

lemma pass_mass {X : ι → Clock} (hx : q.eligible read draw ν X) (l : Fin k → Datum) :
    ν.real {x | (X,l,x) ∈ pass m q read draw A} = ν.real {x | (m.group q X,l,x) ∈ A} := by
  apply measureReal_congr
  filter_upwards [hx.2] with x hn
  exact ⟨fun h => h.2.2,fun h => ⟨hx.1,hn,h⟩⟩

lemma pass_success {f g : Clock → V → Clock} {U : Clock → V → Points} {e σ H : ℝ}
    (hr : Extraction read) (hq : 0 < q.d*q.r)
    (hc : Change q.home.core U f)
    (hg : Change q.core (q.points read (recover q.band read f)) g)
    (hs : ∀ w ∈ A, ∀ i, let X := w.1 i
      let Y := f X w.2.2
      Adds (U X w.2.2) X Y ∧ q.home.succeeds w.2.1 e σ H (U X w.2.2) Y.1) :
    let B := recover q.band read f
    ∀ w ∈ pass m q read B A, ∀ i, let X := w.1 i
      let Y := g X w.2.2
      Adds (q.points read B X w.2.2) X Y ∧
        q.succeeds w.2.1 e σ H (q.points read B X w.2.2) Y.1 := by
  rintro B w ⟨hx,hn,ha⟩ i
  obtain ⟨had,hwin⟩ := hs _ ha i
  obtain ⟨hadd,he,hu⟩ := transfer (m := m) hr hq hc hg (hx i) (hn i) had
  exact ⟨hadd,he.success hu hwin⟩

lemma screen_local (hr : Extraction read) (hq : 0 < q.d*q.r) {G : Set (ι → Clock)}
    (hl : ∀ X Y, (∀ i, Agree q.home.whole (X i).1 (Y i).1) → (X ∈ G ↔ Y ∈ G)) :
    ∀ X Y, (∀ i, Agree q.whole (X i).1 (Y i).1) →
      (X ∈ screen m q read draw ν G ↔ Y ∈ screen m q read draw ν G) :=
  fun _ _ h => and_congr (eligible_local hr hq h) (hl _ _ fun i => m.whole_agree (h i))

lemma screen_agree {G : Set (ι → Clock)}
    (hc : ∀ X ∈ G, ∀ i j, Agree q.home.core (X i).1 (X j).1) :
    ∀ X ∈ screen m q read draw ν G, ∀ i j, Agree q.core (X i).1 (X j).1 := by
  rintro X ⟨hel,hg⟩ i j
  exact m.core_of_agree (hel.1 i).left (hel.1 j).left (hc _ hg i j)

end Strip

end TetrominoDeposition.Sh.Upright.Crossing
