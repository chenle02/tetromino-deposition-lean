/-
Le Chen. T:sh-order. Opposing priced fronts use disjoint launch keys. Book,
Chapter 20.
-/
module

public import TetrominoDeposition.Sh.Contacts.Order
public import TetrominoDeposition.Sh.Anchor.Closure

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set
open scoped ENNReal

namespace TetrominoDeposition.Sh.Contacts

open Graphical

open Shells
open Anchor (pre post path pay used)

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
    ((Anchor.moves_iff hn hrt).mpr ⟨_,hl,hs.trans h0,hf,rfl,rfl⟩)
    ((Anchor.moves_iff hn hsr).mpr ⟨_,he,rfl,hd,rfl,rfl⟩) ?_
  rw [h1, Anchor.pay_split hx (Anchor.on_path hx L I), add_comm (pay _) (pay _)]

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

end TetrominoDeposition.Sh.Contacts
