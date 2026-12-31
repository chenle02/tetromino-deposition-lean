/- Le Chen. Square V.3. Book, Chapter 20. -/
module

public import TetrominoDeposition.Sh.AnchorCylinder.Comparison
public import TetrominoDeposition.Sh.AnchorCylinder.Pieces

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Filter Function
open scoped Classical ENNReal NNReal

namespace TetrominoDeposition.Sh.AnchorCylinder
open Graphical Shells Anchor Exchange Cuts Refill AnchorTestCount
open Shells.Variables (Scales)
universe u

open Shells.CuttingPlanarity

namespace LocalPrice

variable {Q : Box} {n : Counts} {J : Bool} {a b : Layer} {x y : ℤ}
  {p q : History} {v h : ℝ}

variable {k : ℕ} {i : Fin k} {c : Layer}

def entrance (Q : Box) (k : ℕ) (i : Fin k) := before (edge Q k i - Q.d.T)
def exitFace (Q : Box) (k : ℕ) (i : Fin k) := after (edge Q k i + step Q k - Q.d.T)

lemma faces (hr : 0 < Q.r) (hk : 2400 < k) (i : Fin k) :
    band Q.d Q.b.1 (6*Q.r) (entrance Q k i) ∧
    band Q.d Q.b.1 (6*Q.r) (exitFace Q k i) ∧ entrance Q k i ≤ exitFace Q k i := by
  have hs := (partition hr hk).1
  have hm : (i:ℝ) + 1 ≤ k := by exact_mod_cast (show i.val+1 ≤ k from i.isLt)
  have he := (partition hr hk).2.2
  have hl : Q.b.1-6*Q.r ≤ edge Q k i :=
    le_add_of_nonneg_right (by positivity)
  have hu : edge Q k i + step Q k ≤ Q.b.1+6*Q.r := by
    rw [← he,← edge_add]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (by push_cast;exact hm) hs.le)
  refine ⟨⟨.inl rfl,?_⟩,⟨.inr (.inl rfl),?_⟩,?_⟩
  · change |edge Q k i - Q.d.T + Q.d.T - Q.b.1| ≤ _
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  · change |edge Q k i + step Q k - Q.d.T + Q.d.T - Q.b.1| ≤ _
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  · exact Prod.Lex.le_iff.mpr (.inl
      (show edge Q k i - Q.d.T < edge Q k i + step Q k - Q.d.T by linarith))

lemma on_piece :
    c ∈ Icc (entrance Q k i) (exitFace Q k i) ↔ age Q.d c ∈ piece Q k i := by
  change _ ↔ edge Q k i ≤ time c + Q.d.T ∧ time c + Q.d.T ≤ edge Q k i + step Q k
  constructor
  · rintro ⟨hl,hu⟩
    have h₁ : edge Q k i - Q.d.T ≤ time c := Prod.Lex.monotone_fst _ _ hl
    have h₂ : time c ≤ edge Q k i + step Q k - Q.d.T := Prod.Lex.monotone_fst _ _ hu
    exact ⟨by linarith,by linarith⟩
  rintro ⟨hl,hu⟩
  constructor
  · rcases (show edge Q k i - Q.d.T ≤ time c by linarith).eq_or_lt with he|he
    · exact Prod.Lex.le_iff.mpr (.inr ⟨he,Fin.zero_le _⟩)
    exact Prod.Lex.le_iff.mpr (.inl he)
  · rcases (show time c ≤ edge Q k i + step Q k - Q.d.T by linarith).eq_or_lt with he|he
    · exact Prod.Lex.le_iff.mpr (.inr ⟨he,Fin.le_last _⟩)
    exact Prod.Lex.le_iff.mpr (.inl he)

def competitive (Q : Box) (n : Counts) (J : Bool) (a b : Layer) (h : ℝ) (u : History) :=
  path n a b u ∧ u.start ∈ inner Q ∧ u.finish ∈ inner Q ∧
    ∃ z M, IsGreatest (outside Q n J a b u.start u.finish) z ∧
      IsGreatest (choices Q n J a b) M ∧ M - (z + pay u) ≤ h

/-- The remaining local alternatives. Diameter uses the joint price.
The second alternative is the close disjoint pair. -/
def obstacle (Q : Box) (n : Counts) (J : Bool) (a b : Layer) (h d : ℝ) :=
  ∃ u v, competitive Q n J a b h u ∧ competitive Q n J a b h v ∧
    (¬ u.Close v none d ∨ (u.Close v none d ∧ u.Apart v none))

lemma on_slice {h' : ℝ} (hr : 0 < Q.r) (hz : Active Q.d Q.r Q.b)
    (hk : 2400 < k) (hn : good n) (he : NoExit Q n (entrance Q k i) (exitFace Q k i))
    (hp : Retained Q n J h p) (hh : h ≤ h') :
    ∃ u, competitive Q n J (entrance Q k i) (exitFace Q k i) h' u ∧
      ∀ c ∈ Icc (entrance Q k i) (exitFace Q k i), u.site c = p.site c := by
  obtain ⟨ha,hb,hab⟩ := faces hr hk i
  obtain ⟨u,z,M,hu,hx,hy,hs,hz',hM,hm⟩ := retained_slice hr hz ha hb hab hn he hp
  exact ⟨u,⟨hu,hx,hy,z,M,hz',hM,hm.trans hh⟩,hs⟩

theorem obstruction {σ w d : ℝ} (hr : 0 < Q.r) (hz : Active Q.d Q.r Q.b)
    (hk : 2400 < k) (hn : good n) (he : NoExit Q n (entrance Q k i) (exitFace Q k i))
    (hh : σ*Q.B ≤ h) (hd : d ≤ w*Q.W) (hf : PieceFail Q n σ w k (J,i)) :
    obstacle Q n J (entrance Q k i) (exitFace Q k i) h d := by
  obtain ⟨_,p,q,hp,hq,hbad⟩ := hf
  obtain ⟨u,hu,hs⟩ := on_slice hr hz hk hn he hp hh
  obtain ⟨v,hv,ht⟩ := on_slice hr hz hk hn he hq hh
  refine ⟨u,v,hu,hv,?_⟩
  by_cases hc : u.Close v none d
  · refine .inr ⟨hc,?_⟩
    intro c hm
    have hi : c ∈ Icc (entrance Q k i) (exitFace Q k i) := by
      rw [← hu.1.2.1,← hu.1.2.2]
      exact hm.1.2
    obtain ⟨ha,hb,_⟩ := faces hr hk i
    have hspan : c ∈ Icc (pre Q.d.T) (post 0) :=
      ⟨(in_span hr hz ha).1.trans hi.1,hi.2.trans (in_span hr hz hb).2⟩
    obtain ⟨_,h₁,_⟩ := hp.1
    obtain ⟨_,h₂,_⟩ := hq.1
    apply hbad
    constructor
    · intro e hl hg
      have hx := on_piece.mpr hg
      rw [← hs e hx,← ht e hx]
      exact (hc e (on_path hu.1 hl hx) (on_path hv.1 hl hx)).trans hd
    exact ⟨c,⟨on_path h₁.1 hm.1.1 hspan,on_path h₂.1 hm.1.1 hspan,
      (hs c hi).symm.trans (hm.2.2.trans (ht c hi))⟩,on_piece.mp hi⟩
  exact .inl hc

end LocalPrice
end TetrominoDeposition.Sh.AnchorCylinder
