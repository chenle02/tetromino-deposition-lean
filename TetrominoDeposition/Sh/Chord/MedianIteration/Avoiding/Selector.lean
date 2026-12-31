/-
Le Chen. P:sh-chord A4b. One optimizer and the floored maximum avoiding each strip. Book,
Chapters 14 and 20.
-/
module

public import TetrominoDeposition.Sh.Chord.MedianIteration.Avoiding.Events
public import TetrominoDeposition.Cell.RampMovement

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Sh.Link.Marked

open Graphical Cell
open Cell.Chord (recordScore rampTail ramp_moves)

variable {F : ℤ → Set Time} {u : ℝ}

/-- Rank the whole route triple to break ties in the tilted reward. -/
def clearWinner (u : ℝ) (A : Set (List ℤ × ℤ × ℤ)) (p : List ℤ × ℤ × ℤ) :=
  p ∈ A ∧ ∀ r ∈ A, pay .output u r.2 ≤ pay .output u p.2 ∧
    (pay .output u r.2 = pay .output u p.2 → Encodable.encode p ≤ Encodable.encode r)

lemma clear_unique {A : Set (List ℤ × ℤ × ℤ)} {p : List ℤ × ℤ × ℤ}
    (hp : clearWinner u A p) : uniqueAt (clearWinner u A) p := by
  refine ⟨hp,fun r hr => ?_⟩
  have ha := hr.2 p hp.1
  have hb := hp.2 r hr.1
  have he := ha.1.antisymm hb.1
  exact Encodable.encode_injective ((ha.2 he).antisymm (hb.2 he.symm))

lemma clear_winner (u : ℝ) {A : Set (List ℤ × ℤ × ℤ)} (ha : A.Finite) (hne : A.Nonempty) :
    ∃ p, clearWinner u A p := by
  let f := fun p : List ℤ × ℤ × ℤ => pay .output u p.2
  obtain ⟨r,hr,ht⟩ := Set.exists_max_image A f ha hne
  let S := {i ∈ A | f i = f r}
  have hs : S.Finite := ha.subset fun _ h => h.1
  obtain ⟨p,hp,hm⟩ := Set.exists_min_image S Encodable.encode hs ⟨r,hr,rfl⟩
  exact ⟨p,hp.1,fun j hj => ⟨(ht j hj).trans_eq hp.2.symm,
    fun he => hm j ⟨hj,he.trans hp.2⟩⟩⟩

def clearPick {α : Type} (T : Time) (u : ℝ) (F : ℤ → Set Time)
    (f : List ℤ × ℤ × ℤ → α) (a : α) (X : Catalogue) :=
  Graphical.pick (clearWinner u (clearFamily T F X)) f a

lemma clear_winner_meas (T : Time) (u : ℝ) (hf : ∀ z, OrdConnected (F z))
    (r : List ℤ × ℤ × ℤ) : MeasurableSet {X | clearWinner u (clearFamily T F X) r} :=
  (clear_family_meas T hf r).inter (test_forall fun s =>
    test_imp (clear_family_meas T hf s) (test_const (pay .output u s.2 ≤ pay .output u r.2 ∧
      (pay .output u s.2 = pay .output u r.2 → Encodable.encode r ≤ Encodable.encode s))))

lemma clear_pick_meas {α : Type} (T : Time) (u : ℝ) (hf : ∀ z, OrdConnected (F z))
    (f : List ℤ × ℤ × ℤ → α) (a p : α) :
    MeasurableSet {X | clearPick T u F f a X = p} := by
  let : MeasurableSpace α := ⊤
  have hm : Measurable (clearPick T u F f a) :=
    measurable_pick (f:=fun _ => f) (a:=fun _ => a) (clear_winner_meas T u hf)
      (fun _ => measurable_const) measurable_const
  exact hm (t:={p}) trivial

/-- The unrestricted choice is made before testing any halo. -/
lemma exists_selected {μ : Measure Mark} {ρ : Measure Film} [IsProbabilityMeasure ρ]
    (hc : Inputs μ ρ frames flags) (T : Time) (u : ℝ) : ∃ pick, selected ρ T u pick := by
  let pick := clearPick T u (fun _ => ∅) id ([],0,0)
  refine ⟨pick ∘ tape,fun p => (show Measurable tape from measurable_subtypeVal)
    (clear_pick_meas T u (F:=fun _ => ∅) (fun _ => ordConnected_empty) id ([],0,0) p),?_⟩
  filter_upwards [search_event hc.1] with f hf
  obtain ⟨p,hp,he⟩ := route_attained (X:=tape f) hf.1 hf.2 T u
  have ha : p ∈ clearFamily T (fun _ => ∅) (tape f) :=
    (clear_family_iff (X:=tape f) (p:=p) (T:=T) (F:=fun _ => ∅) hf.1).mpr
      (route_clear_empty (top:=true) (t:=T) hp rfl)
  obtain ⟨r,hr⟩ := clear_winner u (clear_family_finite (X:=tape f) hf.1 T _) ⟨p,ha⟩
  have h : (pick ∘ tape) f = r := pick_eq id ([],0,0) (clear_unique hr)
  have hs : r ∈ routes (frames f) (flags f) 0 T 0 :=
    clear_to_route ((clear_family_iff (X:=tape f) (p:=r) hf.1).mp hr.1)
  rw [h]
  exact ⟨hs,(route_pay_le (X:=tape f) hf.1 hf.2 hs u).antisymm (he.symm.trans_le (hr.2 p ha).1)⟩

/-- The fallback is the floored limiting value at minus infinity when
there is no avoiding route. -/
def floorRamp (T a l : Time) (ν : ℝ) (W : ℕ) (i : ℤ) (u : ℝ) (side : Bool) (m z q : ℝ)
    (X : Catalogue) (d : ℝ) : ℝ :=
  Graphical.pick (clearWinner u (clearFamily T (halo T a l ν W i) X))
    (fun r => max d (rampTail side m z q (pay .output u r.2))) (if side then max d 0 else d)

lemma floorRamp_meas (T a l : Time) (ν : ℝ) (W : ℕ) (i : ℤ) (u : ℝ) (side : Bool) (m z q : ℝ) :
    Measurable (uncurry (floorRamp T a l ν W i u side m z q)) := by
  let F := halo T a l ν W i
  have hw := clear_winner_meas T u (halo_connected T a l ν W i)
  refine measurable_pick (p:=fun p : Catalogue × ℝ => clearWinner u (clearFamily T F p.1))
    (f:=fun p r => max p.2 (rampTail side m z q (pay .output u r.2)))
    (a:=fun p => if side then max p.2 0 else p.2)
    (fun r => measurable_fst (hw r)) (fun _ => measurable_snd.max measurable_const) ?_
  cases side
  · exact measurable_snd
  exact measurable_snd.max measurable_const

lemma floorRamp_bounds (T a l : Time) (ν : ℝ) (W : ℕ) (i : ℤ) (u : ℝ) (side : Bool) (m z q : ℝ)
    {x : Catalogue} (hx : good x.1) (hd : exactDepth x.1) (d : ℝ) :
    let Y := floorRamp T a l ν W i u side m z q x d
    let G := rampTail side m z q (recordScore T u x)
    d ≤ Y ∧ Y ≤ max d G ∧ ∀ p : List ℤ × ℤ × ℤ, pay .output u p.2 = recordScore T u x →
      clearRoute (halo T a l ν W i) x.1 x.2 true T 0 p.1 p.2.1 p.2.2 → Y = max d G := by
  let F := halo T a l ν W i
  dsimp only [floorRamp]
  rcases (clearFamily T F x).eq_empty_or_nonempty with h|h
  · have hn (p) : ¬ clearWinner u (clearFamily T F x) p := fun hp => Set.notMem_empty p (h ▸ hp.1)
    rw [pick_default _ _ hn]
    refine ⟨?_,?_,fun p _ hp => ?_⟩
    · cases side
      · exact le_rfl
      exact le_max_left _ _
    · cases side
      · exact le_max_left _ _
      exact max_le_max le_rfl (le_max_right _ _)
    have hm : p ∈ clearFamily T F x := (clear_family_iff (p:=p) hx).mpr hp
    exact (Set.notMem_empty p (h ▸ hm)).elim
  obtain ⟨p,hp⟩ := clear_winner u (clear_family_finite hx T F) h
  rw [pick_eq _ _ (clear_unique hp)]
  have hr : p ∈ routes x.1 x.2 0 T 0 := clear_to_route ((clear_family_iff hx).mp hp.1)
  have hu := route_pay_le hx hd hr u
  refine ⟨le_max_left _ _,max_le_max le_rfl (ramp_moves side m z q hu).1,fun r he hc => ?_⟩
  have hl := (hp.2 r ((clear_family_iff (p:=r) hx).mpr hc)).1
  rw [hu.antisymm (he.symm.trans_le hl)]

lemma floorRamp_same (T a l : Time) (ν : ℝ) (W : ℕ) (i : ℤ) (u : ℝ) (side : Bool) (m z q : ℝ)
    {x y : Catalogue} (hx : good x.1) (_hd : exactDepth x.1) (hy : good y.1)
    (_he : exactDepth y.1)
    (h : ∀ s t, t ∈ Ioc 0 T → t ∉ halo T a l ν W i s → ∀ c g, s-c ∈ footprint g →
      (fires x.1 x.2 c t g ↔ fires y.1 y.2 c t g)) (d : ℝ) :
    floorRamp T a l ν W i u side m z q x d = floorRamp T a l ν W i u side m z q y d := by
  have e : clearFamily T (halo T a l ν W i) x = clearFamily T (halo T a l ν W i) y := by
    ext p
    rw [clear_family_iff hx,clear_family_iff hy]
    exact ⟨clear_transfer (X:=x) (Y:=y) h le_rfl,
      clear_transfer (X:=y) (Y:=x) (fun s t ht hf c g hw => (h s t ht hf c g hw).symm) le_rfl⟩
  unfold floorRamp
  rw [e]

end TetrominoDeposition.Sh.Link.Marked
