/-
Le Chen. I5. Book, Chapter 20. Adapted from SQ1 Q7, Sh/Contacts/ KeyDisjoint, TopPrefix,
AfterSlab.
-/
module

public import TetrominoDeposition.Sh.UprightContacts.Core.Order
public import TetrominoDeposition.Sh.Anchor.Closure
public import TetrominoDeposition.Sh.UprightContacts.Core.Maxima
public import TetrominoDeposition.Sh.UprightContacts.LocalTests

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

section
open MeasureTheory Set
open scoped ENNReal

namespace TetrominoDeposition.Sh.Upright.IntegerContacts

open Graphical

open Shells
open Anchor (pre post used)

variable {n : Counts} {s r t : Time} {p q : History} {A B : Sources} {a : ℤ}

/-- A maximizing prefix on the half-open slab, including an original offer. -/
def topPrefix (n : Counts) (t s : Time) (A : Sources) (p : History) : Prop :=
  path n (pre t) (pre s) p ∧
    ∃ x ∈ A, p.start = x.1 ∧ arrivalScore n t s A p.finish = ((pay p + x.2 : ℝ) : WithBot ℝ)

lemma topPrefix.optimal (hp : PathMaxima) (hc : CutLaw) (hn : good n)
    (hsr : s ≤ r) (hrt : r ≤ t) (h : topPrefix n t s A p) :
    p.site (pre r) ∈ optimalCutSites n t r s A p.finish := by
  obtain ⟨hx,z,hz,h0,h1⟩ := h
  have I : pre r ∈ Icc (pre t) (pre s) :=
    ⟨(Anchor.span_pre hrt).2.2.1, (Anchor.span_pre hsr).2.2.1⟩
  have L : IsLayer none (pre r) := .inl rfl
  obtain ⟨hl,he,hf,hs,hd⟩ := Anchor.cut_path hx L I
  refine optimalCutSites_mem hp hc hn hsr hrt hz
    ((PathProof.moves_iff hn hrt).mpr ⟨_,hl,hs.trans h0,hf,rfl,rfl⟩)
    ((PathProof.moves_iff hn hsr).mpr ⟨_,he,rfl,hd,rfl,rfl⟩) ?_
  rw [h1, PathProof.pay_split hx (Anchor.on_path hx L I), add_comm (pay _) (pay _)]

lemma use_site (hn : regular n) (hst : s ≤ t) (hx : path n (pre t) (pre s) p)
    {u : ℝ} {z : Cell.Tag} (hu : p.Uses u z) :
    ∃ r : Time, s ≤ r ∧ r ≤ t ∧ -(r : ℝ) = u ∧ p.site (pre r) = z.1 := by
  obtain ⟨d,hd,ht,htag⟩ := hu
  obtain ⟨r,hr,hr',_,he,he'⟩ := Anchor.step_info hn (Anchor.span_pre hst) hx hd
  rw [he] at ht
  have hsr : -(r : ℝ) ≤ -(s : ℝ) := Prod.Lex.monotone_fst _ _ hr'
  have hrt : -(t : ℝ) ≤ -(r : ℝ) := Prod.Lex.monotone_fst _ _ hr
  exact ⟨r,NNReal.coe_le_coe.mp (neg_le_neg_iff.mp hsr),NNReal.coe_le_coe.mp (neg_le_neg_iff.mp hrt),ht,
    congrArg Prod.fst (Option.some.inj (he'.symm.trans htag))⟩

/-- Every step, including a stay, uses a launch key. The strict right label is
important in this argument, even when one class has several tied offers. -/
lemma disjoint_keys (hp : PathMaxima) (hc : CutLaw) (hn : good n) (hst : s ≤ t)
    (hx : topPrefix n t s A p) (hy : topPrefix n t s B q)
    (hi : (priced n t s A B a p.finish).1 ≠ ⊥)
    (hA : (priced n t s A B a p.finish).2 ≤ (priced n t s A B a p.finish).1)
    (hB : (priced n t s A B a q.finish).1 < (priced n t s A B a q.finish).2) :
    Disjoint (used n p) (used n q) := by
  apply (Anchor.keys_disjoint hn.1 (Anchor.span_pre hst) hx.1 (Anchor.span_pre hst) hy.1).mpr
  intro u z hu hv
  obtain ⟨r,hsr,hrt,he,h1⟩ := use_site hn.1 hst hx.1 hu
  obtain ⟨r',_,_,he',h2⟩ := use_site hn.1 hst hy.1 hv
  have hr : r = r' := NNReal.coe_injective (neg_injective (he.trans he'.symm))
  subst r'
  exact Set.disjoint_left.mp (opposite_disjoint hc hn hsr hrt hi hA hB)
    (hx.optimal hp hc hn hsr hrt) ((h2.trans h1.symm) ▸ hy.optimal hp hc hn hsr hrt)

end TetrominoDeposition.Sh.Upright.IntegerContacts

end

section
open Set

namespace TetrominoDeposition.Sh.Upright.IntegerContacts

open Graphical Shells
open Anchor (pre used)

variable {n : Counts} {s t : Time} {A B : Sources} {a i : ℤ} {d : ℝ}

/-- An arbitrary finite list may contain repeated sites and repeated offers.
Pick one maximizing offer, then a maximizing history for that offer. -/
lemma exists_topPrefix (hn : good n) (hst : s ≤ t) (hA : A ≠ [])
    (hi : arrivalScore n t s A i ≠ ⊥) :
    ∃ p, topPrefix n t s A p ∧ p.finish = i := by
  obtain ⟨z,hz,he⟩ := exists_offer_eq_arrivalScore n t s i hA
  have hb : best (3/4) n full s t i z.1 ≠ ⊥ := by
    intro hb
    apply hi
    rw [he,hb,WithBot.bot_add]
  obtain ⟨v,hv,cs,hcs⟩ := optimal hn hst hb
  obtain ⟨p,hq,hstart,hfin,_,hpay⟩ := (PathProof.moves_iff hn hst).mp hcs
  refine ⟨p,⟨hq,z,hz,hstart,?_⟩,hfin⟩
  rw [hfin,he,hv,hpay,WithBot.coe_add]

/-- A reached tie belongs to the left list. -/
lemma topPrefix_left (hn : good n) (hst : s ≤ t) (hA : A ≠ [])
    (hi : (priced n t s A B a i).1 ≠ ⊥)
    (hl : (priced n t s A B a i).2 ≤ (priced n t s A B a i).1)
    (hd : (d : WithBot ℝ) ≤ total n t s A B a i) :
    ∃ p, topPrefix n t s A p ∧ p.finish = i ∧
      ∃ z ∈ A, p.start = z.1 ∧ d ≤ pay p + continuation n s p.finish + z.2 := by
  obtain ⟨p,hp,hfin⟩ := exists_topPrefix hn hst hA (i := i) hi
  subst i
  obtain ⟨z,hz,hstart,he⟩ := hp.2
  refine ⟨p,hp,rfl,z,hz,hstart,?_⟩
  unfold total at hd
  dsimp only at hd
  rw [max_eq_left hl] at hd
  change (d : WithBot ℝ) ≤ arrivalScore n t s A p.finish +
    (continuation n s p.finish : WithBot ℝ) at hd
  rw [he,← WithBot.coe_add,WithBot.coe_le_coe] at hd
  exact hd.trans_eq (add_right_comm _ _ _)

/-- Only a strict win belongs to the right list, and the price is paid once. -/
lemma topPrefix_right (hn : good n) (hst : s ≤ t) (hB : B ≠ [])
    (hr : (priced n t s A B a i).1 < (priced n t s A B a i).2)
    (hd : (d : WithBot ℝ) ≤ total n t s A B a i) :
    ∃ p, topPrefix n t s B p ∧ p.finish = i ∧
      ∃ z ∈ B, p.start = z.1 ∧ d ≤ pay p + continuation n s p.finish + z.2 + a := by
  have hi : arrivalScore n t s B i ≠ ⊥ := by
    intro h
    have e : (priced n t s A B a i).2 = ⊥ := by
      change arrivalScore n t s B i + ((a : ℝ) : WithBot ℝ) = ⊥
      rw [h,WithBot.bot_add]
    exact hr.not_ge (e.trans_le bot_le)
  obtain ⟨p,hp,hfin⟩ := exists_topPrefix hn hst hB hi
  subst i
  obtain ⟨z,hz,hstart,he⟩ := hp.2
  refine ⟨p,hp,rfl,z,hz,hstart,?_⟩
  unfold total at hd
  dsimp only at hd
  rw [max_eq_right hr.le] at hd
  change (d : WithBot ℝ) ≤ arrivalScore n t s B p.finish + ((a : ℝ) : WithBot ℝ) +
    (continuation n s p.finish : WithBot ℝ) at hd
  rw [he,← WithBot.coe_add,← WithBot.coe_add,WithBot.coe_le_coe] at hd
  exact hd.trans_eq (by ac_rfl)

/-- Opposite colours need not be adjacent, and the witness for B may
have been listed first. In either order the recovered key sets are disjoint. -/
lemma Both.disjoint_prefixes (e : Both n t s A B a d) (hp : PathMaxima) (hc : CutLaw)
    (hn : good n) (hst : s ≤ t) (hAB : Separated A B) :
    ∃ p q : History, topPrefix n t s A p ∧ topPrefix n t s B q ∧
      Disjoint (used n p) (used n q) ∧
      (∃ z ∈ A, p.start = z.1 ∧ d ≤ pay p + continuation n s p.finish + z.2) ∧
      (∃ z ∈ B, q.start = z.1 ∧ d ≤ pay q + continuation n s q.finish + z.2 + a) := by
  obtain ⟨i,j,hni,hl,hr,hi,hj⟩ : ∃ i j : ℤ,
      (priced n t s A B a i).1 ≠ ⊥ ∧
      (priced n t s A B a i).2 ≤ (priced n t s A B a i).1 ∧
      (priced n t s A B a j).1 < (priced n t s A B a j).2 ∧
      (d : WithBot ℝ) ≤ total n t s A B a i ∧ (d : WithBot ℝ) ≤ total n t s A B a j := by
    obtain ⟨i,j,hcol,hi,hj⟩ := e
    rcases hcol with ⟨hni,hl,hr⟩ | ⟨hnj,hl,hr⟩
    · exact ⟨i,j,hni,hl,hr,hi,hj⟩
    · exact ⟨j,i,hnj,hl,hr,hj,hi⟩
  obtain ⟨p,hp',hpi,hz⟩ := topPrefix_left hn hst hAB.1 hni hl hi
  obtain ⟨q,hq,hqj,hw⟩ := topPrefix_right hn hst hAB.2.1 hr hj
  subst i
  subst j
  exact ⟨p,q,hp',hq,disjoint_keys hp hc hn hst hp' hq hni hl hr,hz,hw⟩

end TetrominoDeposition.Sh.Upright.IntegerContacts

end

section
namespace TetrominoDeposition.Sh.Upright.IntegerContacts

open Graphical Shells
open Anchor (used)
open BarTest (fast twoFast)

variable {n : Counts} {s t u ℓ : Time} {A B : Sources} {a i : ℤ} {d v w gain : ℝ}

/-- Each high prefix furnishes its own fast subinterval. They may differ
in both endpoints. Only inclusion of used keys is needed to transfer
disjointness from the full prefixes. -/
lemma no_both_after_slab (hp : PathMaxima) (hc : CutLaw) (hn : good n)
    (hst : s ≤ t) (hAB : Separated A B)
    (left : ∀ p, topPrefix n t s A p → ∀ z ∈ A, p.start = z.1 →
      d ≤ pay p + continuation n s p.finish + z.2 →
      ∃ r, used n r ⊆ used n p ∧ fast n v u ℓ i w gain r)
    (right : ∀ q, topPrefix n t s B q → ∀ z ∈ B, q.start = z.1 →
      d ≤ pay q + continuation n s q.finish + z.2 + a →
      ∃ r, used n r ⊆ used n q ∧ fast n v u ℓ i w gain r)
    (hex : ¬ twoFast n v u ℓ i w gain) :
    ¬ Both n t s A B a d := by
  intro e
  obtain ⟨p,q,htp,htq,hd,⟨z,hz,hp0,hp1⟩,⟨y,hy,hq0,hq1⟩⟩ :=
    e.disjoint_prefixes hp hc hn hst hAB
  obtain ⟨p',hs₁,hf₁⟩ := left p htp z hz hp0 hp1
  obtain ⟨q',hs₂,hf₂⟩ := right q htq y hy hq0 hq1
  exact hex ⟨p',q',hd.mono hs₁ hs₂,hf₁,hf₂⟩

end TetrominoDeposition.Sh.Upright.IntegerContacts

end
