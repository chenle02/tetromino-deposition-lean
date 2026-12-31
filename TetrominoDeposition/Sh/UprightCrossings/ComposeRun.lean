/-
Le Chen. T:sh-order, I13e–g. D3. Sequential insertion in separate boxes, and a measurable
test for success when all the individual insertions succeed. Book, Chapter 20. Adapts
Sh.AnchorCrossings.ComposeRun.
-/
module

public import TetrominoDeposition.Sh.UprightCrossingsTarget
public import TetrominoDeposition.Shells.Lines.Records
import TetrominoDeposition.Exchange.Radii.Output

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory Set Function
open scoped Classical

namespace TetrominoDeposition.Sh.Upright.Crossing.Compose

open Shells
open Cell (Tag)
open Shells.Diameter (Region)
open Shells.Lines (Clock Change Adds Agree)

variable {I V : Type} {R : I → Region} {U : I → Clock → V → Points}
  {f : I → Clock → V → Clock} {s : List I} {X Y : Clock} {x : I → V}

/-- Apply changes from the head to the tail. -/
def run (f : I → Clock → V → Clock) (s : List I) (X : Clock) (x : I → V) : Clock :=
  s.foldl (fun Y i => f i Y (x i)) X

/-- Every proposed addition succeeds at the step where it is applied. -/
def Good (U : I → Clock → V → Points) (f : I → Clock → V → Clock) :
    List I → Clock → (I → V) → Prop
  | [], _, _ => True
  | i :: l, Y, x => Adds (U i Y (x i)) Y (f i Y (x i)) ∧ Good U f l (f i Y (x i)) x

/-- Compare each single change at X with the same change at the current clock Y. -/
def exams (f : I → Clock → V → Clock) : List I → Clock → Clock → (I → V) → Prop
  | [], _, _, _ => True
  | i :: l, X, Y, x =>
    (f i X (x i) = X ∨ f i Y (x i) ≠ Y) ∧ exams f l X (f i Y (x i)) x

def Pass (f : I → Clock → V → Clock) (s : List I) (X : Clock) (x : I → V) : Prop :=
  exams f s X X x

lemma same_meas {A : Type*} [MeasurableSpace A] {g h : A → Clock}
    (hg : Measurable g) (hh : Measurable h) : MeasurableSet {w | g w = h w} :=
  Exchange.Radii.same_meas.preimage (hg.prodMk hh)

lemma empty_iff {N : Points} (h : Adds N X Y) : Y = X ↔ N = ∅ := by
  constructor
  · rintro rfl
    exact Set.eq_empty_iff_forall_notMem.mpr fun p hp =>
      h.1 p hp p.2 ((h.2 _ _).mpr (.inr hp))
  · rintro rfl
    exact Subtype.ext (Lines.launch_ext Y.2 X.2 fun t z => by simp [h.2])

variable [MeasurableSpace V]

lemma run_meas (hf : ∀ i, Measurable (uncurry (f i))) (s : List I) :
    Measurable (uncurry (run f s)) := by
  induction s with
  | nil => exact measurable_fst
  | cons i l ih =>
    have h : Measurable (fun w : Clock × (I → V) => f i w.1 (w.2 i)) :=
      (hf i).comp (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd))
    exact ih.comp (h.prodMk measurable_snd)

lemma pass_meas (hf : ∀ i, Measurable (uncurry (f i))) (s : List I) :
    MeasurableSet {w : Clock × (I → V) | Pass f s w.1 w.2} := by
  suffices H : ∀ g : Clock × (I → V) → Clock, Measurable g →
      MeasurableSet {w | exams f s w.1 (g w) w.2} from H _ measurable_fst
  induction s with
  | nil => intro g _; simp [exams]
  | cons i l ih =>
    intro g hg
    have m (u : Clock × (I → V) → Clock) (hu : Measurable u) :
        Measurable (fun w => f i (u w) (w.2 i)) :=
      (hf i).comp (hu.prodMk ((measurable_pi_apply i).comp measurable_snd))
    exact ((same_meas (m _ measurable_fst) measurable_fst).union
      (same_meas (m g hg) hg).compl).inter (ih _ (m g hg))

lemma agree_other {D E : Region} {N : Points} {Z : Clock}
    (ha : D.apart E) (h : Adds N Y Z)
    (hin : ∀ u ∈ N, u.1 ∈ Ioo D.lo D.hi ∧ u.2.1 ∈ D.sites)
    (he : Agree E X.1 Y.1) : Agree E X.1 Z.1 := by
  intro t ht z hz
  rw [he t ht z hz,h.2]
  refine (or_iff_left fun hn => ?_).symm
  obtain ⟨⟨h₁,h₂⟩,hs⟩ := hin (t,z) hn
  rcases ha with ha|ha|ha
  · exact h₂.not_ge (ha.trans ht.1)
  · exact h₁.not_ge (ht.2.trans ha)
  · exact Set.disjoint_left.mp ha hs hz

lemma step_iff {D : Region} {P : Clock → V → Points} {g : Clock → V → Clock}
    {v : V} (h : Change D P g) (he : Agree D X.1 Y.1) (hx : Adds (P X v) X (g X v)) :
    (g X v = X ∨ g Y v ≠ Y) ↔ Adds (P Y v) Y (g Y v) := by
  rw [empty_iff hx,h.reads X Y he v]
  constructor
  · intro hh
    apply h.adds
    intro u hu z hz
    rcases hh with he|hne
    · exact (he ▸ hu : u ∈ (∅ : Points))
    · exact hne (h.stays Y v ⟨u,hu,z,hz⟩)
  · intro hy
    rw [← empty_iff hy]
    exact Classical.em _

theorem pass_iff (hc : ∀ i, Change (R i) (U i) (f i))
    (hs : s.Pairwise (fun i j => (R i).apart (R j)))
    (ha : ∀ i ∈ s, Adds (U i X (x i)) X (f i X (x i))) :
    Pass f s X x ↔ Good U f s X x := by
  suffices H : ∀ Y : Clock, (∀ i ∈ s, Agree (R i) X.1 Y.1) →
      (exams f s X Y x ↔ Good U f s Y x) from H X fun _ _ _ _ _ _ => Iff.rfl
  induction s with
  | nil => intro Y _; simp [exams,Good]
  | cons i l ih =>
    intro Y he
    obtain ⟨hap,hp⟩ := List.pairwise_cons.mp hs
    rw [exams,Good,step_iff (hc i) (he i List.mem_cons_self) (ha i List.mem_cons_self)]
    refine and_congr_right fun hy =>
      ih hp (fun j hj => ha j (List.mem_cons_of_mem _ hj)) _ fun j hj => ?_
    exact agree_other (hap j hj) hy ((hc i).inside Y (x i)).2 (he j (List.mem_cons_of_mem _ hj))

/-- On a successful draw the union uses the original points in every box. -/
theorem good_adds (hc : ∀ i, Change (R i) (U i) (f i))
    (hs : s.Pairwise (fun i j => (R i).apart (R j))) (hg : Good U f s X x) :
    Adds {u | ∃ i ∈ s, u ∈ U i X (x i)} X (run f s X x) := by
  induction s generalizing X with
  | nil => exact ⟨by simp,fun _ _ => by simp [run]⟩
  | cons i l ih =>
    obtain ⟨hap,hp⟩ := List.pairwise_cons.mp hs
    obtain ⟨hi,hl⟩ := hg
    have ha := ih hp hl
    have he (j : I) (hj : j ∈ l) : U j X (x j) = U j (f i X (x i)) (x j) :=
      (hc j).reads _ _ (agree_other (hap j hj) hi ((hc i).inside X (x i)).2
        (fun _ _ _ _ => Iff.rfl)) _
    refine ⟨?_,fun t z => ?_⟩
    · rintro u ⟨j,hj,hu⟩ z hz
      rcases List.mem_cons.mp hj with rfl|hj
      · exact hi.1 _ hu z hz
      · exact ha.1 _ ⟨j,hj,he j hj ▸ hu⟩ z ((hi.2 _ _).mpr (.inl hz))
    · change Launch (run f l (f i X (x i)) x).1 t z ↔ _
      rw [ha.2,hi.2,or_assoc]
      refine or_congr_right ⟨?_,?_⟩
      · rintro (hu|⟨j,hj,hu⟩)
        · exact ⟨i,List.mem_cons_self,hu⟩
        · exact ⟨j,List.mem_cons_of_mem _ hj,(he j hj).symm ▸ hu⟩
      · rintro ⟨j,hj,hu⟩
        rcases List.mem_cons.mp hj with rfl|hj
        · exact .inl hu
        · exact .inr ⟨j,hj,he j hj ▸ hu⟩

theorem pass_of_good (hc : ∀ i, Change (R i) (U i) (f i))
    (hs : s.Pairwise (fun i j => (R i).apart (R j))) (hg : Good U f s X x) :
    Pass f s X x := by
  have ha := good_adds hc hs hg
  refine (pass_iff hc hs ?_).mpr hg
  exact fun i hi => (hc i).adds X (x i) fun p hp => ha.1 p ⟨i,hi,hp⟩

end TetrominoDeposition.Sh.Upright.Crossing.Compose
