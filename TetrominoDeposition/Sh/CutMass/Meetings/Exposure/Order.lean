/- Le Chen. V.1. Selection decreases off the trace and passage increases. Book, Chapters 16
and 20. -/
module

public import TetrominoDeposition.Sh.CutMass.Meetings.Exposure.Readers

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal

namespace TetrominoDeposition.Sh.Cuts.Parts.Supply.Meetings.Exposure

open Graphical (Time Counts Clocks)
open Shells Shells.Diameter Shells.Selected
open Cell (AxisZ Tag RecordZ stored)
open Anchor (Sources fromList pay)
open SlabCost (cost)
universe u

variable {m n : ℕ} {T a t L v W H : ℝ} {A : Sources} {right : Bool}
  {c : Fin m → Layer} {b : Fin m → ℤ} {X Y : AxisZ} {p : History}
  {D : Fin n → Finset ℤ} {E : Set AxisZ} {u : ℝ} {z : Tag}

lemma extra (hquiet : ∀ w, ¬ Launch X u w)
    (hnew : ∀ s w, Launch Y s w ↔ Launch X s w ∨ (s = u ∧ w = z))
    (hp : slab a t X p) :
    ∃ q, slab a t Y q ∧ q.start = p.start ∧ pay p ≤ pay q ∧
      ∀ d, IsLayer none d → d ∈ Icc (before a) (after (a+t)) → q.site d = p.site d := by
  obtain ⟨q,hq,hs,_,_,hm⟩ := stay_insert (CuttingPlanarity.cutting X)
    (CuttingPlanarity.cutting Y) hquiet hnew hp
  exact ⟨q,hq,hs,Nat.cast_le.mpr
    (Crossing.Confined.length_le hp hq (fun s w h => (hnew s w).mpr (.inl h)) hm),hm⟩

lemma delete (hquiet : ∀ w, ¬ Launch X u w)
    (hnew : ∀ s w, Launch Y s w ↔ Launch X s w ∨ (s = u ∧ w = z))
    (hp : picked T A right Y p) (hx : slab 0 T X p) : picked T A right X p := by
  obtain ⟨s,hl,hs⟩ := hp.1.2
  have lift (q : History) (w : ℝ) (hq : slab 0 T X q) (hw : fromList A q w) :
      ∃ q' w', slab 0 T Y q' ∧ fromList A q' w' ∧ w ≤ w' ∧
        ∀ d, p.On none d → q'.site d = q.site d := by
    obtain ⟨i,hi,rfl⟩ := hw
    obtain ⟨q',hf,hi',hk,he⟩ := extra hquiet hnew hq
    exact ⟨q',_,hf,⟨i,hi'.trans hi,rfl⟩,add_le_add_right hk _,fun d hd =>
      he d hd.1 ((slab_on hx).mp hd).2⟩
  have hm : IsGreatest {v | ∃ q, slab 0 T X q ∧ fromList A q v} s := by
    refine ⟨⟨p,hx,hl⟩,?_⟩
    rintro w ⟨q,hq,hw⟩
    obtain ⟨q',w',hf,hg,hj,_⟩ := lift q w hq hw
    exact hj.trans (hs.2 ⟨q',hf,hg⟩)
  refine ⟨⟨hx,s,hl,hm⟩,?_⟩
  rintro q ⟨hq,w,hw,hmax⟩ d hd
  have heq := hmax.unique hm
  subst w
  obtain ⟨q',w',hf,hg,hj,he⟩ := lift q s hq hw
  have hsw : w' = s := le_antisymm (hs.2 ⟨q',hf,hg⟩) hj
  subst w'
  unfold LeadsAt
  rw [← he d hd]
  exact hp.2 q' ⟨hf,s,hg,hs⟩ d hd

lemma trace_down
    (hE : Reads (pattern T A right c b a L D) E) : Decreases a L D E := by
  intro X Y hX hY u z hq he hy
  obtain ⟨p,hp,hl,hd⟩ := (hE.2 Y hY).mp hy
  refine (hE.2 X hX).mpr ⟨p,?_,hl,hd⟩
  by_cases h : OffTrace a L D u z.1
  · have hn : ∀ s w, Launch Y s w ↔ Launch X s w ∨ (s = u ∧ w = z) := by
      simp only [he,h,and_true,implies_true]
    refine delete hq hn hp (splice_persist hp.1.1 fun s _ _ e => ?_)
    rw [hn]
    refine or_iff_left ?_
    rintro ⟨rfl,hv⟩
    obtain ⟨j,hj,hm⟩ := h
    exact hm ((hd _ _).mpr ⟨_,strip_before hj,congrArg Prod.fst hv⟩)
  · have hh : ∀ s w, Launch Y s w ↔ Launch X s w := by
      simp only [he,h,and_false,or_false,implies_true]
    unfold picked wins at hp ⊢
    rwa [slab_agrees hh]

lemma test_up (hc : Fits a t c) (hE : Reads (fun X => ∃ p, passes v a t W H c b X p) E) :
    Rises E := by
  intro X Y hX hY u z hq he hx
  obtain ⟨p,hp,hk,hs⟩ := (hE.2 X hX).mp hx
  obtain ⟨q,hf,_,hg,hm⟩ := extra hq he hp
  refine (hE.2 Y hY).mpr ⟨q,hf,le_trans ?_ hk,fun i => ?_⟩
  · rw [cost,cost,History.duration,History.duration,hf.2.1,hf.2.2,hp.2.1,hp.2.2]
    exact sub_le_sub_left hg _
  · rw [hm _ (hc i).1 (hc i).2]
    exact hs i

end TetrominoDeposition.Sh.Cuts.Parts.Supply.Meetings.Exposure
