/-
Le Chen. T:sh-order, I13e–g. D3. The translated relative code defines a change for every
input. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.UprightCrossings.Translate.Draw
public import TetrominoDeposition.Sh.UprightCrossings.Translate.Apply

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

variable {V : Type} [MeasurableSpace V] {q : Strip} {read : Reader} {draw : Code → V → Code}
  {U : Clock → V → Points} {f : Clock → V → Clock}

def code (q : Strip) (read : Reader) (draw : Code → V → Code) (X : Clock) (x : V) :=
  draw (read q.band (q.a,q.z) X.1) x

lemma code_meas (hr : Extraction read) (hq : 0 < q.d*q.r)
    (hm : Measurable (uncurry draw)) : Measurable (uncurry (q.code read draw)) :=
  hm.comp ((read_meas hr hq).prodMap measurable_id)

lemma recover_true (hr : Extraction read) (hq : 0 < q.d*q.r)
    (hc : Change q.home.core U f) (ht : ∀ X x u, u ∈ U X x → u.2.2 = true) :
    ∀ X x u, u ∈ q.points read (recover q.band read f) X x → u.2.2 = true := by
  intro X x u hu
  let d := read q.band (q.a,q.z) X.1
  have he := (recover_iff hr hq hc d x (u.1-q.a) (u.2.1-q.z,u.2.2)).mp hu.1
  exact ht (source q.band d) x (u.1-q.a,u.2.1-q.z,u.2.2) (Compose.step_sub hc _ _ he)

lemma change (hr : Extraction read) (hq : 0 < q.d*q.r)
    (hm : Measurable (uncurry draw)) (hd : ∀ d x, Proper q.band (draw d x)) :
    ∃ g, Change q.core (q.points read draw) g := by
  let o := (q.a,q.z)
  let D := q.code read draw
  have hp (X : Clock) (x : V) : Proper q.band (D X x) := hd _ x
  let g (X : Clock) (x : V) : Clock :=
    ⟨applied o X (D X x),applied_regular (hp X x) o X⟩
  refine ⟨g,⟨?_,?_,?_,?_,?_,?_⟩⟩
  · exact measurable_comap_iff.mpr ((applied_meas o).comp
      (measurable_fst.prodMk (code_meas hr hq hm)))
  · intro X Y he x
    unfold points proposed
    rw [read_eq hr hq he]
  · intro X x
    exact ⟨(added_finite o (D X x)).subset fun _ hu => hu.1,
      fun u hu => inside_iff.mp (added_inside (hp X x) hu.1)⟩
  · rintro X x ⟨t,z⟩ hp' ⟨s,w⟩ hw h
    change t = s at h
    subst s
    have he : (z.1-q.z,z.2) = (w.1-q.z,w.2) :=
      proper_tag (hp X x) (t := t-q.a) hp'.1 hw.1
    have hi : z.1-q.z = w.1-q.z := congrArg Prod.fst he
    have hb : z.2 = w.2 := (Prod.ext_iff.mp he).2
    have hz : z = w := Prod.ext (sub_left_inj.mp hi) hb
    rw [hz]
  · intro X x he
    have hc : clear o X (D X x) := by
      intro t z hz w hw
      by_cases ht : t = 0
      · exact Selected.zero_quiet _ _ (ht ▸ hw)
      exact he (t,z) ⟨hz,ht⟩ w hw
    exact ⟨he,(applied_spec (hp X x) hc).2⟩
  · rintro X x ⟨u,hu,z,hz⟩
    have hn : ¬ clear o X (D X x) := fun h => h _ _ hu.1 z hz
    exact Subtype.ext (ite_eq_right hn)

end Strip

end TetrominoDeposition.Sh.Upright.Crossing
