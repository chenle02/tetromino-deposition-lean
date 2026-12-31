/-
Le Chen. I10i V.1. Book, Chapter 20. Adapts
Shells.Selected.{StayChosen,TraceOrder,TracePass} and Sh.UprightMeet.InspectChosen for upright
payments.
-/
module

public import TetrominoDeposition.Sh.UprightExposure.Stay

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal

namespace TetrominoDeposition.Sh.Upright.Trace

open Shells
open Shells.Selected hiding Chosen Observed Avoiding Exposure Draw
open Cell (AxisZ)
open Diameter (slab)

section Deletion
variable {m : ℕ} {site : Fin m → ℤ} {r : Fin m → ℝ} {right : Bool}
  {T v a t : ℝ} {X : AxisZ} {p q : History} {L : Test}

variable {Y : AxisZ} {u : ℝ} {z : Cell.Tag}

private lemma win_iff {f : Price} :
    Near X 0 T f 0 p ↔ slab 0 T X p ∧ ∃ s, scored f p s ∧
      ∀ q u, slab 0 T X q → scored f q u → u ≤ s := by
  constructor
  · rintro ⟨hp,s,M,hs,hM,hsl⟩
    exact ⟨hp,s,hs,fun q u hq hu => (hM.2 ⟨q,hq,hu⟩).trans (sub_nonpos.mp hsl)⟩
  · rintro ⟨hp,s,hs,h⟩
    exact ⟨hp,s,s,hs,⟨⟨p,hp,hs⟩,fun _ ⟨q,hq,hu⟩ => h q _ hq hu⟩,sub_nonpos.mpr le_rfl⟩

lemma chosen_delete (h : Cutting X) (h' : Cutting Y) (hquiet : ∀ w, ¬ Launch X u w)
    (hnew : ∀ s w, Launch Y s w ↔ Launch X s w ∨ (s = u ∧ w = z))
    (hp : Chosen T site r right Y p) (hx : slab 0 T X p) :
    Chosen T site r right X p := by
  obtain ⟨_,s,hs,hmax⟩ := win_iff.mp hp.1
  have lift (q : History) (w : ℝ) (hq : slab 0 T X q) (hsq : scored (Free site r) q w) :
      ∃ q' w', slab 0 T Y q' ∧ scored (Free site r) q' w' ∧ w ≤ w' ∧
        ∀ c, p.On none c → q'.site c = q.site c := by
    obtain ⟨i,hi,rfl⟩ := hsq
    obtain ⟨q',hw,hi',hj',hr,he⟩ := stay_insert h h' hquiet hnew hq
    refine ⟨q',i+pay q',hw,⟨i,?_,rfl⟩,add_le_add_right hr _,?_⟩
    · rwa [hi',hj']
    · intro c hc
      exact he c hc.1 ((Diameter.slab_on hx).mp hc).2
  have hwin : Near X 0 T (Free site r) 0 p := by
    refine win_iff.mpr ⟨hx,s,hs,fun q w hq hsq => ?_⟩
    obtain ⟨q',w',hq',hsc,he,_⟩ := lift q w hq hsq
    exact he.trans (hmax _ _ hq' hsc)
  refine ⟨hwin,fun q hq c hc => ?_⟩
  obtain ⟨hb,u,hu,hm⟩ := win_iff.mp hq
  obtain ⟨q',w',hq',hsc,he,hsite⟩ := lift q u hb hu
  rw [← hsite c hc]
  exact hp.2 q' (win_iff.mpr ⟨hq',w',hsc,
    fun a b ha hb => (hmax a b ha hb).trans ((hm _ _ hx hs).trans he)⟩) c hc

end Deletion

open Cell (AxisZ Tag RecordZ ClockField storeField stored clocksOf insertAt)
open Graphical (Time Counts)
variable {n : ℕ} {D : Fin n → Finset ℤ} {a t L u : ℝ} {z : Tag}
  {X Y : AxisZ} {x y f : RecordZ} {Z : ClockField} {E B : Set AxisZ}

variable {m : ℕ} {site : Fin m → ℤ} {r : Fin m → ℝ} {right : Bool} {T : ℝ}
  {A : Set AxisZ}

lemma trace_decreases (cut : ∀ X, RegularAxis X → Cutting X)
    (hL : 0 ≤ L) (ht : (n:ℝ)*L = t) (hA : Observed T a t site r right A)
    (hB : Reads (Draw T a L site r right D) B) : Decreases a L D (A ∩ B) := by
  intro X Y hX hY u z hq he hy
  obtain ⟨p,hp,hd⟩ := (hB.2 Y hY).mp hy.2
  have hi (h : OffTrace a L D u z.1) : u ∈ Icc a (a+t) ∧ p.site (before u) ≠ z.1 := by
    obtain ⟨j,hj,hn⟩ := h
    have hb := strip_before hj
    have hh := trace_inside hL ht j hb.2
    refine ⟨⟨Prod.Lex.monotone_fst _ _ hh.1,Prod.Lex.monotone_fst _ _ hh.2⟩,fun hk => ?_⟩
    exact hn ((hd _ _).mpr ⟨_,hb,hk⟩)
  have hw : Chosen T site r right X p := by
    by_cases h : OffTrace a L D u z.1
    · have hn : ∀ s w, Launch Y s w ↔ Launch X s w ∨ (s = u ∧ w = z) := by
        simp only [he,h,and_true,implies_true]
      refine chosen_delete (cut X hX) (cut Y hY) hq hn hp
        (Diameter.splice_persist (chosen_slab hp) fun s _ _ e => ?_)
      rw [hn]
      refine or_iff_left ?_
      rintro ⟨rfl,hv⟩
      exact (hi h).2 (congrArg Prod.fst hv)
    · have hh : ∀ s w, Launch Y s w ↔ Launch X s w := by
        simp only [he,h,and_false,or_false,implies_true]
      unfold Chosen Near at hp ⊢
      rwa [slab_agrees hh]
  refine ⟨(hA.2 X Y hX hY p p hw hp ⟨rfl,?_⟩).mpr hy.1,(hB.2 X hX).mpr ⟨p,hw,hd⟩⟩
  intro s hs w
  rw [he]
  refine (or_iff_left ?_).symm
  rintro ⟨rfl,_,ho⟩
  exact hs (hi ho).1

variable {v : ℝ} {J : Test}

lemma passing_positive (ha : 0 ≤ a)
    (hE : Reads (fun X => ∃ p, Passes v a t J X p) E) : PositiveHalf E := by
  intro x y f hx hy hf
  have hs : slab a t (x,y) = slab a t (x,f) := by
    have h (s : ℝ) (hl : before a ≤ before s) (z : Tag) :
        Launch (x,y) s z ↔ Launch (x,f) s z := by
      rcases (ha.trans (show a ≤ s from Prod.Lex.monotone_fst _ _ hl)).eq_or_lt with h|h
      · rw [← h]
        exact iff_of_false (zero_quiet _ _) (zero_quiet _ _)
      · simp only [Launch,ite_eq_left h]
    funext p
    exact propext ⟨fun hp => Diameter.splice_persist hp (fun s hl _ _ => h s hl _),
      fun hp => Diameter.splice_persist hp (fun s hl _ _ => (h s hl _).symm)⟩
  rw [hE.2 _ (hx.axis hy),hE.2 _ (hx.axis hf)]
  simp only [Passes,hs]

lemma passing_rises (cut : ∀ X, RegularAxis X → Cutting X) (hj : J.fits a t)
    (hE : Reads (fun X => ∃ p, Passes v a t J X p) E) : Rises E := by
  intro X Y hX hY u z hq he hx
  obtain ⟨p,hp⟩ := (hE.2 X hX).mp hx
  exact (hE.2 Y hY).mpr (passing_insert (cut X hX) (cut Y hY) hq he hj hp)

end TetrominoDeposition.Sh.Upright.Trace
