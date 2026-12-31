/-
Le Chen. Measurable tests for the two sets of connections. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Free.Objects
public import TetrominoDeposition.Shells.Diameter.SeeScore

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Function Filter
open scoped ENNReal NNReal

namespace TetrominoDeposition.Shells.Free

open Cell (AxisZ)
open Variables (Scales Shape)

open Diameter (Visible)

private lemma bridge_at (v A : ℝ) (a b : Layer) (i j : ℤ) :
    Visible id (fun X => ∃ p, Endpoints X none a b i j p ∧ p.cost v ≤ A) := by
  have h : Visible id (fun X => ∃ p : History, p.Across X none a b ∧ p.start = i ∧
      p.finish = j ∧ v * (time b - time a) - p.reward ≤ A) := by
    refine Visible.path measurable_id fun p hp =>
      (Visible.of_meas (measurableSet_eq_fun hp.start measurable_const)).and
        ((Visible.of_meas (measurableSet_eq_fun hp.finish measurable_const)).and ?_)
    exact Visible.of_meas (measurableSet_le (measurable_const.sub hp.reward) measurable_const)
  refine h.congr fun X _ => ⟨?_,?_⟩
  · rintro ⟨p,hp,hi,hj,hs⟩
    exact ⟨p,⟨hp,hi,hj⟩,by rwa [History.cost,History.duration,hp.2.2,hp.2.1]⟩
  · rintro ⟨p,⟨hp,hi,hj⟩,hs⟩
    exact ⟨p,hp,hi,hj,by rwa [History.cost,History.duration,hp.2.2,hp.2.1] at hs⟩

private lemma bridge_all {ι : Type} {J : Set ι} (hJ : J.Countable) {E : ι → AxisZ → Prop}
    (h : ∀ i, Visible id (E i)) : Visible id (fun X => ∀ i ∈ J, E i X) := by
  have := hJ.to_subtype
  have he : Visible id (fun X => ∀ i : J, E i X) := Visible.all (fun i => h i.val)
  exact he.congr fun _ _ => by simp only [Subtype.forall]

lemma bridge_read (S : Scales) (v C a s : ℝ) (z i j : ℤ) :
    ∃ F : Set AxisZ, Reads (Bridges S v C a s z i j) F := by
  change Visible id (Bridges S v C a s z i j)
  unfold Bridges
  exact (bridge_all (cuts_countable a s) fun l =>
    bridge_all (Set.to_countable _) fun x => bridge_at _ _ _ _ _ _).and
    (bridge_all (cuts_countable a s) fun u =>
      bridge_all (Set.to_countable _) fun y => bridge_at _ _ _ _ _ _)

end TetrominoDeposition.Shells.Free
