/-
Le Chen. Both totals after the clocks of one slab are changed. Book, Chapter 15. The clocks
after the slab are the old ones, so the prefixes keep their scores and the totals rise with
the score from k.
-/
module

public import TetrominoDeposition.Cell.ContactStart

@[expose] public section
noncomputable section

open Function Set Filter
open scoped Topology

namespace TetrominoDeposition.Cell.ContactRaise

open Graphical IncrementSupply

/-- After the time s the two fields differ by a constant on each stream. -/
def SameAfter (s : Time) (x x' : ClockField) : Prop :=
  ∀ p, ∃ c d : ℕ, ∀ v, s ≤ v → x' p v + c = x p v + d

lemma redraw_after {S : Set ℤ} {a s : Time} (has : a ≤ s) {x : ClockField}
    (hx : ∀ p, Monotone (x p)) (y : ClockField) :
    SameAfter s x (BoxRedraw.redraw S a s x y) := by
  intro p
  by_cases hp : p.1 ∈ S
  · refine ⟨x p s, region (BoxRedraw.outside S a s) x (p,0,a) +
      region (BoxRedraw.strip S a s) y (p,a,s), fun v hv => ?_⟩
    have hm := hx p hv
    simp only [BoxRedraw.redraw, BoxRedraw.join, hp, ite_true]
    rw [min_eq_right (has.trans hv), min_eq_right hv, max_eq_right has, max_eq_left hv,
      BoxRedraw.region_after hv]
    omega
  · refine ⟨x p 0, 0, fun v _ => ?_⟩
    have hm : x p 0 ≤ x p v := hx p bot_le
    simp only [BoxRedraw.redraw, BoxRedraw.join, hp, ite_false]
    rw [BoxRedraw.region_off hp]
    omega

lemma SameAfter.later {s r : Time} {x x' : ClockField} (h : SameAfter s x x') (hsr : s ≤ r) :
    SameAfter r x x' := fun p =>
  let ⟨c,d,hc⟩ := h p
  ⟨c,d,fun v hv => hc v (hsr.trans hv)⟩

/-- A jump of an integer path is read from the times just before it. -/
lemma jump_iff {f : Time → ℕ} (hf : Monotone f) {s u : Time} (hsu : s < u) :
    leftLim f u < f u ↔ ∀ v ∈ Ioo s u, f v < f u := by
  constructor
  · intro h v hv
    exact (hf.le_leftLim hv.2).trans_lt h
  · intro h
    have hne : (𝓝[<] u).NeBot := nhdsLT_neBot_of_exists_lt ⟨s,hsu⟩
    have ht := hf.tendsto_leftLim u
    rw [nhds_discrete, tendsto_pure] at ht
    obtain ⟨v,hv,hI⟩ := (ht.and (Ioo_mem_nhdsLT hsu)).exists
    rw [← hv]
    exact h v hI

variable {n n' : Counts} {B B' : Bits} {s t : Time}

lemma stream_mono (hn : regular n) (B : Bits) (p : Tag) : Monotone (fieldOf n B p) :=
  ((decomposition n hn B).2 p.2 |>.1 p.1).2.1

lemma launch_same (hn : regular n) (hn' : regular n')
    (h : SameAfter s (fieldOf n B) (fieldOf n' B')) {u : Time} (hu : s < u) (y : ℤ) (e : Bool) :
    ring (stream e n B) y u ↔ ring (stream e n' B') y u := by
  obtain ⟨c,d,hc⟩ := h (y,e)
  refine and_congr_right fun _ => ?_
  refine (jump_iff (stream_mono hn B (y,e)) hu).trans
    (Iff.trans ?_ (jump_iff (stream_mono hn' B' (y,e)) hu).symm)
  refine forall₂_congr fun v hv => ?_
  have h1 := hc v hv.1.le
  have h2 := hc u hu.le
  omega

lemma fires_iff (hn : regular n) (B : Bits) (y : ℤ) (u : Time) (g : Mark) :
    fires n (marks B) y u g ↔ ∃ e, cell e = g ∧ ring (stream e n B) y u := by
  constructor
  · rintro ⟨hr,hg⟩
    exact ⟨_,hg,(stream_ring hn B _).mpr ⟨hr,rfl⟩⟩
  · rintro ⟨e,he,hr⟩
    obtain ⟨h1,h2⟩ := (stream_ring hn B e).mp hr
    exact ⟨h1, by simp only [marks, h2, he]⟩

lemma fires_same (hn : regular n) (hn' : regular n')
    (h : SameAfter s (fieldOf n B) (fieldOf n' B')) {u : Time} (hu : s < u) (y : ℤ) (g : Mark) :
    fires n (marks B) y u g ↔ fires n' (marks B') y u g := by
  rw [fires_iff hn, fires_iff hn']
  exact exists_congr fun e => and_congr_right fun _ => launch_same hn hn' h hu y e

lemma route_same {b b' : Marks} (h : ∀ u, s < u → ∀ y g, fires n b y u g ↔ fires n' b' y u g)
    {y x q : ℤ} {w : Set Time} {cs : List ℤ} (hw : w ⊆ Ioi s) (hr : Route n b s y w cs x q) :
    Route n' b' s y w cs x q := by
  have hc : ∀ u, s < u → ∀ y, cover n b y u ↔ cover n' b' y u := fun u hu y =>
    exists_congr fun a => exists_congr fun g => and_congr_left fun _ => h u hu a g
  induction hr with
  | stop none => exact .stop fun u hu hv => none u hu ((hc u (hw hu) _).mpr hv)
  | step hu fire hit last read tail ih =>
    exact .step hu ((h _ (hw hu) _ _).mp fire) hit
      (fun v hv hv' => last v hv ((hc v (hw hv) _).mpr hv')) read (ih fun _ hv => hv.1)

/-- The passages after s are those of the old clocks. -/
lemma passage_same (hn : regular n) (hn' : regular n')
    (h : SameAfter s (fieldOf n B) (fieldOf n' B')) (x y : ℤ) :
    passage n' (marks B') s t x y = passage n (marks B) s t x y := by
  have hf := fun u hu y g => fires_same hn hn' h (u := u) hu y g
  have hw : weightsAt n' (marks B') s t x y = weightsAt n (marks B) s t x y := by
    ext q
    exact exists_congr fun cs => ⟨route_same (fun u hu y g => (hf u hu y g).symm) fun _ hv => hv.1,
      route_same hf fun _ hv => hv.1⟩
  unfold passage
  rw [hw]

/-- The two totals from k rise by the gain G of the remaining score. -/
lemma raised {s₁ : Time} {y a k : ℤ} {D E G : ℝ} (hn : regular n) (hn' : regular n')
    (h : SameAfter s₁ (fieldOf n B) (fieldOf n' B'))
    (hG : rest n (marks B) s₁ k + G ≤ rest n' (marks B') s₁ k)
    (hl : ((D - E : ℝ) : WithBot ℝ) ≤
      left n (marks B) t s₁ k + ((rest n (marks B) s₁ k : ℝ) : WithBot ℝ))
    (hr : ((D - E : ℝ) : WithBot ℝ) ≤ right n (marks B) t s₁ y k + ((a:ℝ) : WithBot ℝ) +
      ((rest n (marks B) s₁ k : ℝ) : WithBot ℝ)) :
    ((D - E + G : ℝ) : WithBot ℝ) ≤
        left n' (marks B') t s₁ k + ((rest n' (marks B') s₁ k : ℝ) : WithBot ℝ) ∧
      ((D - E + G : ℝ) : WithBot ℝ) ≤ right n' (marks B') t s₁ y k + ((a:ℝ) : WithBot ℝ) +
        ((rest n' (marks B') s₁ k : ℝ) : WithBot ℝ) := by
  have step : ∀ U : WithBot ℝ, ((D - E : ℝ) : WithBot ℝ) ≤
      U + ((rest n (marks B) s₁ k : ℝ) : WithBot ℝ) → ((D - E + G : ℝ) : WithBot ℝ) ≤
      U + ((rest n' (marks B') s₁ k : ℝ) : WithBot ℝ) := by
    intro U hU
    cases U with
    | bot => exact absurd hU (by rw [WithBot.bot_add]; exact not_le.mpr (WithBot.bot_lt_coe _))
    | coe v =>
      rw [← WithBot.coe_add, WithBot.coe_le_coe] at hU ⊢
      linarith
  have e0 : left n' (marks B') t s₁ k = left n (marks B) t s₁ k :=
    congrArg lift (passage_same hn hn' h k 0)
  have e1 : right n' (marks B') t s₁ y k = right n (marks B) t s₁ y k :=
    congrArg lift (passage_same hn hn' h k y)
  rw [e0, e1]
  exact ⟨step _ hl, step _ hr⟩

end TetrominoDeposition.Cell.ContactRaise
