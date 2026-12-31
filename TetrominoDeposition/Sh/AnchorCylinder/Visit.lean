/- Le Chen. Square V.3. Book, Chapter 20. -/
module

public import TetrominoDeposition.Sh.AnchorCylinder.Product
public import TetrominoDeposition.Sh.AnchorCylinder.Connectors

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

open AnchorPanel

namespace Bands

variable {L R : Weights} {n : Counts} {p q : History}
  {a b c d v h g : ℝ} {I J : Set ℤ}

open LocalPrice

variable {m f : Counts} {s t u : Layer} {k : ℕ} {e : Fin k → ℤ × ℤ} {π : Fin k → ℝ}

lemma face_between {i : ℕ} (hl : Covers n a b v h I L) (hi : i < L.1) (hab : a ≤ b) :
    IsLayer none (face L i) ∧ a ≤ time (face L i) ∧ time (face L i) ≤ b := by
  obtain ⟨_,hh⟩ := (hl.1 i hi).1
  rcases hh with he|he|⟨z,hz,_,he|he⟩ <;> rw [he]
  · exact ⟨.inl rfl,le_rfl,hab⟩
  · exact ⟨.inr (.inl rfl),hab,le_rfl⟩
  · exact ⟨.inl rfl,hz⟩
  · exact ⟨.inr (.inl rfl),hz⟩

def pairPrices (L R : Weights) (m : Counts) (I : Set ℤ) (a b : ℝ) (i : Index L R) :=
  bestLinks I m (face L i.1) (face R i.2) (before a) (after (a+b))
    (site L i.1) (site R i.2)

/-- Eligibility on the whole interval. Only the two inner-face sites
are tested here. The collection inequality comes from the outer bands. -/
def Eligible (n : Counts) (s t : Layer) (a b h : ℝ) (I : Set ℤ)
    (L R : Weights) (p : History) :=
  Own n s t h p ∧ p.site (before a) ∈ I ∧ p.site (after (a+b)) ∈ I ∧
  1 ≤ ∑ i : Index L R, if both L R p i then wt L R i else 0

lemma visit_near {i : Index L R} (hp : Eligible n s t a b h I L R p)
    (hs : Splice n m f a (a+b)) (ha : a ≤ 0) (hb : a+b ≤ 0)
    (hl : lists (pairPrices L R m I a b i) e π) (hi : both L R p i)
    (hx : IsLayer none (face L i.1)) (hy : IsLayer none (face R i.2))
    (h₁ : s ≤ face L i.1) (h₂ : face L i.1 ≤ before a)
    (h₃ : before a ≤ after (a+b)) (h₄ : after (a+b) ≤ face R i.2)
    (h₅ : face R i.2 ≤ t) (ht : t ≤ post 0) :
    ∃ w, AnchorPanel.Near f a b e π h w ∧
      ∀ c ∈ Icc (before a) (after (a+b)), w.site c = p.site c := by
  have hle := h₂.trans (h₃.trans h₄)
  have hleft := on_path hp.1.1 hx ⟨h₁,hle.trans h₅⟩
  have hright := on_path hp.1.1 hy ⟨h₁.trans hle,h₅⟩
  obtain ⟨q,hq,hq₁,hq₂,hsite⟩ := own_part hp.1 hleft hright hle
  have hl' : lists (bestLinks I m (face L i.1) (face R i.2) (before a) (after (a+b))
      q.start q.finish) e π := by
    rw [hq₁.trans hi.1,hq₂.trans hi.2]
    exact hl
  have hx' := on_path hq.1 (show IsLayer none (before a) from .inl rfl) ⟨h₂,h₃.trans h₄⟩
  have hy' := on_path hq.1 (show IsLayer none (after (a+b)) from .inr (.inl rfl))
    ⟨h₂.trans h₃,h₄⟩
  have hsites (c : Layer) (hc : c ∈ Icc (before a) (after (a+b))) : q.site c = p.site c :=
    hsite _ ⟨h₂.trans hc.1,hc.2.trans h₄⟩
  obtain ⟨w,hw,he⟩ := middle_near hq hs ha hb (h₅.trans ht) hl' hx' hy' h₃
    (by rw [hsites _ ⟨le_rfl,h₃⟩];exact hp.2.1)
    (by rw [hsites _ ⟨h₃,le_rfl⟩];exact hp.2.2.1)
  exact ⟨w,hw,fun c hc => (he c hc).trans (hsites c hc)⟩

end Bands

end TetrominoDeposition.Sh.AnchorCylinder
