module

public import TetrominoDeposition.Cell.FixedMeetLower.Records

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Cell.MeetBound

open Graphical

variable {n : Counts} {b : Bits} {y x q : ℤ} {w : Set Time} {cs : List ℤ}

lemma add_force {S : Set Point} (hs : S.Finite) {e : Bool} {u : Time} {c : ℤ}
    (ht : ∀ p ∈ S, p.2 < u) (hc : c ∈ readers (cell e)) (hf : Forces S (y+c) q) :
    Forces (insert ((y,e),u) S) y (weight (cell e) 0 c + q) := by
  intro n b hn f T hits ord
  let p : Point := ((y,e),u)
  have hh := hits p (mem_insert _ _)
  obtain ⟨s,hsu,hb⟩ := before_last (f:=f) hs hh.1.1.1 (fun r hr =>
    ord r (.inr hr) p (mem_insert _ _) (ht r hr))
  have h := hf n b hn f s (fun r hr => ⟨(hits r (.inr hr)).1,hb r hr⟩)
    (fun i hi j hj => ord i (.inr hi) j (.inr hj))
  rw [Int.cast_add,add_comm]
  exact (add_le_add_left h _).trans (through_launch hn hh.1 hsu hh.2 hc)

def Records (n : Counts) (b : Bits) (w : Set Time) (y x q : ℤ) (S : Set Point) : Prop :=
  S.Finite ∧ (∀ p ∈ S, p.2 ∈ w ∧ HasPoint n b p.1 p.2 ∧ Splits n b y w x q p) ∧
    Forces S y q

/-- The recursive right endpoint is open. On cutting at a recorded
launch the earlier piece includes that launch. -/
lemma record (h : Route n (marks b) 0 y w cs x q) (left : w ⊆ Ioi 0)
    (down : ∀ t ∈ w, Ioc 0 t ⊆ w) : ∃ S, Records n b w y x q S := by
  induction h with
  | stop no =>
    refine ⟨∅,finite_empty,by simp,?_⟩
    intro n b hn f T _ _
    simpa only [Int.cast_zero] using flat_nonneg hn b T _
  | @step y w u i g c rest x q hu fire hit last read tail ih =>
    obtain ⟨hj,_⟩ := fits_launch (cell_fit b) fire hit read
    rw [Finset.mem_singleton] at hj
    have hy := sub_eq_zero.mp hj
    subst y
    let e := b (i,leftLim (n i) u)
    have hg : cell e = g := fire.2
    subst g
    obtain ⟨S,hs,hm,hf⟩ := ih (fun _ h => h.1)
      (fun _ h _ hv => ⟨hv.1,hv.2.trans_lt h.2⟩)
    rw [sub_self] at hit ⊢
    refine ⟨insert ((i,e),u) S,hs.insert _,?_,add_force hs (fun p hp => (hm p hp).1.2) read hf⟩
    rintro p (rfl|hp)
    · refine ⟨hu,⟨fire.1,rfl⟩,c :: rest,[],_,0,?_,.stop ?_,(add_zero _).symm⟩
      · have H := Route.step (n:=n) (b:=marks b) (x:=i) (w:=Ioc 0 u)
          ⟨left hu,le_rfl⟩ fire (by simpa using hit) (fun _ h _ => h.2) read tail
        simpa only [sub_self] using H
      · exact fun t ht h => ht.2.not_ge (last t ht.1 h)
    · obtain ⟨hv,hh,l,r,a,d,he,hl,hq⟩ := hm p hp
      have hlt : p.2 < u := hv.2
      have hi : Ioo 0 u ∩ Ioi p.2 = Ioo p.2 u := by
        ext t
        exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨hv.1.trans h.1,h.2⟩,h.1⟩⟩
      rw [hi] at hl
      refine ⟨down u hu ⟨hv.1,hlt.le⟩,hh,l,c :: r,a,_,he,
        .step ⟨hu,hlt⟩ fire (by simpa using hit) (fun _ h => last _ h.1) read hl,?_⟩
      rw [sub_self,hq,add_left_comm]

end TetrominoDeposition.Cell.MeetBound
