/-
Le Chen. I10a. Read the selected winner once, including the absolute exit for each paid
stay. P:sh-bar-count, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.UprightPathsProofSelect

@[expose] public section
noncomputable section

open MeasureTheory Set Function
open scoped NNReal Classical

namespace TetrominoDeposition.Sh.Upright.PathProof.Reader

open Graphical Shells Diameter CuttingPlanarity
open Anchor (Face layer axis)

variable {k : ℕ} {pairs : Bool} {w : Problem k} {i : Entry k}

def decode (d : Decision) : Time × ℤ × ℤ :=
  let x := (d.tag.getD (0,true)).1
  ((-time d.post).toNNReal,x,x+d.move)

/-- Only indices below the separately recorded length are queried. -/
def record (w : Problem k) (j : ℕ) (i : Entry k) : Time × ℤ × ℤ :=
  (((hist w i).steps[j]?).map decode).getD (0,0,0)

lemma record_meas (i : Entry k) : Measurable fun z : Problem k × ℕ => record z.1 z.2 i := by
  apply measurable_from_prod_countable_left
  intro j
  simp only [record,hist,Anchor.Probe.hist,readHistory,List.getElem?_map]
  cases i.2.2[j]? with
  | none => exact measurable_const
  | some e =>
    exact (e.1.stamp_meas.comp (Anchor.axis_meas.comp measurable_fst)).neg.real_toNNReal.prodMk
      (measurable_const (a := (e.1.tag.1,e.1.tag.1 + e.2)))

lemma record_spec (hn : good w.1) (hab : Anchor.Span (lo w) (hi w))
    (hp : path w.1 (lo w) (hi w) (hist w i)) (j : ℕ) (d : Decision)
    (hd : (hist w i).steps[j]? = some d) :
    ∃ t x, d.post = Anchor.post t ∧ d.tag = some (x,true) ∧ ring w.1 x t ∧
      (hist w i).site (Anchor.pre t) = x ∧ (hist w i).site (Anchor.post t) = x + d.move ∧
      record w j i = (t,x,x+d.move) := by
  have hm := List.mem_of_getElem? hd
  obtain ⟨t,_,_,hr,he,hz⟩ := Anchor.step_info hn.1 hab hp hm
  refine ⟨t,_,he,hz,hr,rfl,site_move hp.1 hm he,?_⟩
  simp [record,hd,decode,hz,he,Anchor.post]

theorem extremeReader : ExtremeReader := by
  intro k hk r
  obtain ⟨D,hD,hsub,huniq⟩ := refine_test (outer_meas (k := k) r)
  let site := fun z : Problem k × Face =>
    pick (D z.1) (fun i => (hist z.1 i).site (layer z.2)) 0
  let len := fun w => pick (D w) (fun i => i.2.2.length) 0
  let trace := fun z : Problem k × ℕ => pick (D z.1) (record z.1 z.2) (0,0,0)
  refine ⟨site,len,trace,?_,?_,?_,?_⟩
  · exact measurable_pick (Ω := Problem k × Face) (A := ℤ) (p := fun z => D z.1)
      (f := fun z i => (hist z.1 i).site (layer z.2))
      (fun i => measurable_fst (hD i)) (fun i => site_meas i measurable_fst measurable_snd)
      measurable_const
  · exact measurable_pick (p := D) (f := fun _ i => i.2.2.length)
      hD (fun _ => measurable_const) measurable_const
  · exact measurable_pick (Ω := Problem k × ℕ) (A := Time × ℤ × ℤ) (p := fun z => D z.1) (f := fun z => record z.1 z.2)
      (fun i => measurable_fst (hD i)) record_meas measurable_const
  · intro n hn a b hab A
    let w : Problem k := (n,a,b,A)
    obtain ⟨i,hu⟩ := huniq w (outer_exists (w := w) hn hab hk r)
    have hp := outer_extreme (w := w) hn (hsub _ _ hu.1)
    refine ⟨hist w i,hp,fun c _ => pick_eq (fun e => (hist w e).site (layer c)) 0 hu,?_,?_⟩
    · exact (pick_eq (fun e : Entry k => e.2.2.length) 0 hu).trans (by simp [hist,Anchor.Probe.hist,readHistory])
    · intro j d hd
      change ∃ t x, _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ pick (D w) (record w j) (0,0,0) = (t,x,x+d.move)
      rw [pick_eq _ _ hu]
      exact record_spec (w := w) hn hab hp.1.1 j d hd

end TetrominoDeposition.Sh.Upright.PathProof.Reader
