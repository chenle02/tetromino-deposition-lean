/-
Le Chen. I5. Book, Chapter 20. Adapted from SQ1 Q7, Sh/Contacts/ ReaderRoute.
-/
module

public import TetrominoDeposition.Sh.UprightContacts.Core.Order

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

section
open MeasureTheory Set

namespace TetrominoDeposition.Sh.Upright.IntegerContacts.Reader

open Graphical

/-- The common horizon T indexes all keys. The lower endpoint s can
vary with the record, including in every recursive open window. -/
def trace (n : Counts) (T s : Time) : List ℤ → ℤ → Set Time → ℤ → Prop
  | [], y, w, x => x = y ∧ ∀ p, ¬visible n (Cell.marks full) T y w p
  | c :: cs, y, w, x => ∃ p : Key, latest n (Cell.marks full) T y w p ∧
      c ∈ readers (Cell.marks full p) ∧
      trace n T s cs (p.1 + c) (Ioo s (stamp n T p)) x

lemma trace_iff {n : Counts} (hn : regular n) {s T : Time} (cs : List ℤ) (y x : ℤ)
    {w : Set Time} (hw : ∀ v ∈ w, v ≤ T) :
    trace n T s cs y w x ↔ ∃ q, Route n (Cell.marks full) s y w cs x q := by
  induction cs generalizing y w with
  | nil =>
    rw [trace]
    constructor
    · rintro ⟨rfl,hnone⟩
      refine ⟨0, .stop ?_⟩
      rintro u hu ⟨a,g,ha,hg⟩
      obtain ⟨p,hp,_⟩ := visible_index hn hw hu ha hg
      exact hnone p hp
    · rintro ⟨q,hr⟩
      cases hr with
      | stop no => exact ⟨rfl, fun _ h => no _ h.2.1 (visible_cover hn h)⟩
  | cons c cs ih =>
    rw [trace]
    constructor
    · rintro ⟨p,hp,hc,ht⟩
      obtain ⟨q,hq⟩ := (ih (p.1+c) (w := Ioo s (stamp n T p))
        (fun _ h => h.2.le.trans (hw _ hp.1.2.1))).mp ht
      refine ⟨_, .step hp.1.2.1 (stamp_spec hn hp.1.1 _) hp.1.2.2 ?_ hc hq⟩
      rintro u hu ⟨a,g,ha,hg⟩
      obtain ⟨p',hp',he,_⟩ := visible_index hn hw hu ha hg
      exact he.ge.trans (hp.2 p' hp')
    · rintro ⟨q,hr⟩
      cases hr with
      | @step _ _ u _ _ _ _ _ _ hu fire hit last read tail =>
        obtain ⟨p,hp,ht,ha,hg⟩ := latest_unique hn hw hu fire hit last
        refine ⟨p,hp.1,by rwa [hg],?_⟩
        rw [ha,ht]
        exact (ih _ (w := Ioo s u) (fun _ h => h.2.le.trans (hw _ hu))).mpr ⟨_,tail⟩

variable {Ω : Type*} [MeasurableSpace Ω] {N : Ω → Counts} {s : Ω → Time}

lemma trace_meas (hN : Measurable N) (hs : Measurable s) (T : Time) (cs : List ℤ)
    (y x : ℤ) (w : Ω → Set Time)
    (hw : ∀ p : Key, MeasurableSet {ω | stamp (N ω) T p ∈ w ω}) :
    MeasurableSet {ω | trace (N ω) T (s ω) cs y (w ω) x} := by
  have hb : Measurable (fun _ : Ω => Cell.marks full) := measurable_const
  induction cs generalizing y w with
  | nil =>
    simp only [trace]
    exact (test_const _).inter (test_forall fun p =>
      (visible_measurable hN hb hw y p).compl)
  | cons c cs ih =>
    simp only [trace]
    refine test_exists fun p => (latest_measurable hN hb hw y p).inter
      ((test_const _).inter (ih (p.1+c) (fun ω => Ioo (s ω) (stamp (N ω) T p)) ?_))
    intro q
    exact (measurableSet_lt hs (stamp_measurable hN T q)).inter
      (measurableSet_lt (stamp_measurable hN T q) (stamp_measurable hN T p))

end TetrominoDeposition.Sh.Upright.IntegerContacts.Reader

end
