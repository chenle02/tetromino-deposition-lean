/-
Le Chen. T:sh-order. The single and double exclusions after a successful redraw.
Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.Contacts.Compare
public import TetrominoDeposition.Sh.Contacts.UpperBest
public import TetrominoDeposition.Sh.Contacts.AfterSlab

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set
open scoped ENNReal

namespace TetrominoDeposition.Sh.Contacts

open Graphical

open Shells
open Anchor (path pre pay used)
open AnchorTest (fast band connected twoFast)

/-- Local information on an old record m, a new record n, and one
deterministic slab. The point connection has a one-site margin for a
possible last jump. Only the two exclusions concern the new field. -/
structure Control (n m : Counts) (u ℓ : Time) (i : ℤ) (w v b h ε C : ℝ) : Prop where
  change : Change n m u (u+ℓ) i w
  velocity : 0 ≤ v
  scale : 0 < b * ℓ
  err : ε * ℓ ≤ 0.001 * b * ℓ ∧
    v * (ε * ℓ) + (2 * w + 2 + h) ≤ 0.001 * b * ℓ
  conn : connected m v u ℓ i (w+1) ε C
  space : ∀ y ∈ Ioc u (u+ℓ), ∀ j ∈ band i (w+1), ∀ k ∈ band i (w+1),
    |continuation m y j - continuation m y k| ≤ |(j : ℝ) - k| + h
  single : ¬ ∃ p, fast n v u ℓ i w (3 * b * ℓ) p
  double : ¬ twoFast n v u ℓ i w (0.995 * b * ℓ)

variable {n m : Counts} {t s u ℓ : Time} {p : History} {i : ℤ} {w v b h ε C : ℝ}
    {A B : Sources}

/-- An upper bound at every starting time and site. -/
lemma Control.upper (H : Control n m u ℓ i w v b h ε C)
    (hp : PathMaxima) (hs : ScoreMaxima) (hn : good n) (hm : good m)
    (t : Time) (j : ℤ) : continuation n t j ≤ continuation m t j + 3.001 * b * ℓ := by
  obtain ⟨q,hq,h0,he⟩ := continuation_path hp hs hn t j
  have htail : 0 ≤ continuation n 0 q.finish := by
    obtain ⟨r,_,_,hr⟩ := continuation_path hp hs hn 0 q.finish
    rw [← hr]
    exact Nat.cast_nonneg _
  rcases H.change.bound_or_fast (s := 0) hp hs hn hm bot_le bot_le hq H.velocity H.err H.conn H.space
      (g := 3 * b * ℓ) (by linarith only [H.scale]) with htop | ⟨r,_,hf⟩
  · rw [h0,he] at htop
    linarith only [htop,htail]
  · exact (H.single ⟨r,hf⟩).elim

lemma Control.high (H : Control n m u ℓ i w v b h ε C)
    (hp : PathMaxima) (hs : ScoreMaxima) (hn : good n) (hm : good m)
    (hst : s ≤ t) (hsu : s ≤ u) (hq : path n (pre t) (pre s) p)
    (htop : continuation m t p.start + 0.998 * b * ℓ ≤ pay p + continuation n s p.finish) :
    ∃ r, used n r ⊆ used n p ∧ fast n v u ℓ i w (0.995 * b * ℓ) r := by
  refine (H.change.bound_or_fast hp hs hn hm hst hsu hq H.velocity H.err H.conn H.space
    (g := 0.995 * b * ℓ) (by linarith only [H.scale])).resolve_left ?_
  intro he
  linarith only [he,htop,H.scale]

/-- Opposite labels below the slab would force two disjoint fast portions. -/
lemma Control.no_both (H : Control n m u ℓ i w v b h ε C)
    (hp : PathMaxima) (hs : ScoreMaxima) (hc : CutLaw) (hn : good n) (hm : good m)
    (hst : s ≤ t) (hsu : s ≤ u) (hAB : Separated A B) (a : ℤ) :
    ¬ Both n t s A B a (jointBest m t A B a + 0.998 * b * ℓ) := by
  apply no_both_after_slab hp hc hn hst hAB _ _ H.double
  · intro p htop z hz h0 hu
    refine H.high hp hs hn hm hst hsu htop.1 ?_
    rw [h0]
    linarith only [hu,left_le_jointBest m t B a hz]
  · intro p htop z hz h0 hu
    refine H.high hp hs hn hm hst hsu htop.1 ?_
    rw [h0]
    linarith only [hu,right_le_jointBest m t A a hz]

end TetrominoDeposition.Sh.Contacts
