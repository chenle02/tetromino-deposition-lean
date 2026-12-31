/-
Le Chen. Selection persists after deleting a launch missed by the winner. Book, Chapter
16.
-/
module

public import TetrominoDeposition.Shells.Selected.StayInsert

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells.Selected

open Cell (AxisZ)
open Variables (Scales)
open Diameter (slab)

open Diameter (Visible Layout LayerRead Probe probe probe_read probe_pair slab_on
  layer_const maximum_iff maximum_unique)

variable {m : ℕ} {site : Fin m → ℤ} {r : Fin m → ℝ} {right : Bool}
  {T v a t : ℝ} {X : AxisZ} {p q : History} {L : Test}

variable {Y : AxisZ} {u : ℝ} {z : Cell.Tag}

lemma chosen_delete (h : Cutting X) (h' : Cutting Y) (hquiet : ∀ w, ¬ Launch X u w)
    (hnew : ∀ s w, Launch Y s w ↔ Launch X s w ∨ (s = u ∧ w = z))
    (hp : Chosen T site r right Y p) (hx : slab 0 T X p) :
    Chosen T site r right X p := by
  obtain ⟨s,_,hs,_,_⟩ := hp.1
  have hm : Maximum (slab 0 T Y) (Free site r) ↑s := hs
  have ha := (winner_score hm).mp hp.1
  have hb : Scores (slab 0 T X) (Free site r) p s := ⟨hx,ha.2⟩
  have lift (q : History) (w : ℝ) (hq : Scores (slab 0 T X) (Free site r) q w) :
      ∃ q' w', Scores (slab 0 T Y) (Free site r) q' w' ∧ w ≤ w' ∧
        ∀ c, p.On none c → q'.site c = q.site c := by
    obtain ⟨hq,i,hi,rfl⟩ := hq
    obtain ⟨w,hw,hi',hj',hr,he⟩ := stay_insert h h' hquiet hnew hq
    refine ⟨w,i+w.reward,⟨hw,i,?_,rfl⟩,add_le_add_right (Int.cast_le.mpr hr) _,?_⟩
    · rwa [hi',hj']
    · intro c hc
      exact he c hc.1 ((slab_on hx).mp hc).2
  have hm' : Maximum (slab 0 T X) (Free site r) ↑s := by
    refine maximum_iff.mpr ⟨⟨p,hb⟩,fun q w hq => ?_⟩
    obtain ⟨q',w',hq',he,_⟩ := lift q w hq
    exact he.trans ((maximum_iff.mp hm).2 _ _ hq')
  refine ⟨(winner_score hm').mpr hb,fun q hq c hc => ?_⟩
  obtain ⟨q',w',hq',he,hsite⟩ := lift q s ((winner_score hm').mp hq)
  have hw := le_antisymm ((maximum_iff.mp hm).2 _ _ hq') he
  subst w'
  rw [← hsite c hc]
  exact hp.2 q' ((winner_score hm).mpr hq') c hc

end TetrominoDeposition.Shells.Selected
