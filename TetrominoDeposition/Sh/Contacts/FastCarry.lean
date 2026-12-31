/-
Le Chen. T:sh-order. Transfer the one- and two-path exclusions through the enlarged
box. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.Anchor.Closure
public import TetrominoDeposition.Sh.AnchorTestsTarget
public import TetrominoDeposition.Cell.SlabWinSet

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Set Function

namespace TetrominoDeposition.Sh.Contacts

open Graphical Shells
open Anchor (pre path)
open AnchorTest (inside band fast twoFast)
open Cell (Bits ClockField SitePaths clocksOf fieldOf field_sites counts_mono left_near markOf)
open Cell.BoxRedraw (redraw)
open Cell.Competition (countsOf)

variable {n m : Counts} {s ℓ : Time} {p : History} {i : ℤ} {v w W g : ℝ}

/-- Only the departure site is queried by transfer. An interval in the
closed slab may include the decision at s, for which both records are quiet. -/
lemma inside_carry (hn : regular n) (hm : regular m)
    (hns : ∀ j, ¬ ring n j s) (hms : ∀ j, ¬ ring m j s)
    (eq : ∀ j ∈ band i W, ∀ t ∈ Ioc s (s + ℓ), ring n j t ↔ ring m j t)
    {a b : Layer} (hab : inside s ℓ a b) (hp : path n a b p)
    (conf : ∀ c ∈ Icc p.first p.last, p.site c ∈ band i W) :
    path m a b p := by
  refine Anchor.transfer hn hm hab.1 hp ?_
  intro t ht ht'
  have h₁ : -(t : ℝ) ≤ -(s : ℝ) :=
    Prod.Lex.monotone_fst _ _ (ht'.trans hab.2.2)
  have h₂ : -((s + ℓ : Time) : ℝ) ≤ -(t : ℝ) :=
    Prod.Lex.monotone_fst _ _ (hab.2.1.trans ht)
  have hst : s ≤ t := NNReal.coe_le_coe.mp (neg_le_neg_iff.mp h₁)
  have hte : t ≤ s + ℓ := NNReal.coe_le_coe.mp (neg_le_neg_iff.mp h₂)
  rcases hst.eq_or_lt with he | he
  · subst t
    exact iff_of_false (hns _) (hms _)
  · have hc : pre t ∈ Icc p.first p.last :=
      ⟨hp.2.1.trans_le ht,((Anchor.pre_le_post t).trans ht').trans_eq hp.2.2.symm⟩
    exact eq _ (conf _ hc) t ⟨he,hte⟩

lemma fast_carry (hn : regular n) (hm : regular m)
    (hns : ∀ j, ¬ ring n j s) (hms : ∀ j, ¬ ring m j s)
    (eq : ∀ j ∈ band i W, ∀ t ∈ Ioc s (s + ℓ), ring n j t ↔ ring m j t)
    (conf : ∀ p, fast n v s ℓ i w g p → ∀ c ∈ Icc p.first p.last, p.site c ∈ band i W)
    (hf : fast n v s ℓ i w g p) : fast m v s ℓ i w g p := by
  have hc := conf p hf
  obtain ⟨a,b,hab,hp,hbeg,hpay⟩ := hf
  exact ⟨a,b,hab,inside_carry hn hm hns hms eq hab hp hc,hbeg,hpay⟩

/-- The two paths may have different time windows. Their intrinsic
separation is independent of the record's indexing of the clocks. -/
lemma twoFast_carry (hn : regular n) (hm : regular m)
    (hns : ∀ j, ¬ ring n j s) (hms : ∀ j, ¬ ring m j s)
    (eq : ∀ j ∈ band i W, ∀ t ∈ Ioc s (s + ℓ), ring n j t ↔ ring m j t)
    (conf : ∀ p, fast n v s ℓ i w g p → ∀ c ∈ Icc p.first p.last, p.site c ∈ band i W)
    (h₂ : twoFast n v s ℓ i w g) : twoFast m v s ℓ i w g := by
  obtain ⟨p,q,hd,fp,fq⟩ := h₂
  refine ⟨p,q,?_,fast_carry hn hm hns hms eq conf fp,fast_carry hn hm hns hms eq conf fq⟩
  have cp := conf p fp
  have cq := conf q fq
  obtain ⟨a,b,hab,hp,_,_⟩ := fp
  obtain ⟨c,d,hcd,hq,_,_⟩ := fq
  have hp' := inside_carry hn hm hns hms eq hab hp cp
  have hq' := inside_carry hn hm hns hms eq hcd hq cq
  exact (Anchor.keys_disjoint hm hab.1 hp' hcd.1 hq').mpr
    ((Anchor.keys_disjoint hn hab.1 hp hcd.1 hq).mp hd)

variable {a e : Time} {x y : ClockField}

/-- Redrawing S with the clocks of n copies all its rings on (a,e].
The count indices at those rings need not coincide. -/
lemma redraw_rings (hx : SitePaths x) (hn : regular n) (B : Bits)
    (S : Set ℤ) (hae : a ≤ e) :
    ∀ j ∈ S, ∀ t ∈ Ioc a e, ring n j t ↔
      ring (countsOf (redraw S a e x (fieldOf n B))) j t := by
  intro j hj t ht
  let z := redraw S a e x (fieldOf n B)
  have eq (r : Mark) : fires n (Cell.marks B) j t r ↔
      fires (countsOf z) (Cell.marks (markOf z)) j t r :=
    Cell.Slab.redraw_fires hae hx hn B hj ht r
  constructor
  · intro h
    exact ((eq (Cell.marks B (j,leftLim (n j) t))).mp ⟨h,rfl⟩).1
  · intro h
    exact ((eq (Cell.marks (markOf z) (j,leftLim (countsOf z j) t))).mpr ⟨h,rfl⟩).1

/-- At the lower boundary the clocks still belong to the exterior record. -/
lemma redraw_quiet (hx : SitePaths x) (hy : SitePaths y)
    (hxa : ∀ j, ¬ ring (countsOf x) j a) (S : Set ℤ) (hae : a ≤ e) :
    ∀ j, ¬ ring (countsOf (redraw S a e x y)) j a := by
  intro j h
  have hz : SitePaths (redraw S a e x y) := Cell.Slab.redraw_sites hae hx hy
  have eq : ∀ r ≤ a, countsOf (redraw S a e x y) j r = countsOf x j r := fun r hr =>
    congrArg₂ (· + ·) (Cell.Slab.redraw_before hae hx _ hr) (Cell.Slab.redraw_before hae hx _ hr)
  obtain ⟨q₁,h₁,g₁⟩ := left_near (counts_mono hz j) h.1
  obtain ⟨q₂,h₂,g₂⟩ := left_near (counts_mono hx j) h.1
  have hq : max q₁ q₂ < a := max_lt h₁ h₂
  refine hxa j ⟨h.1,?_⟩
  rw [← g₂ _ (le_max_right _ _) hq, ← eq _ hq.le, g₁ _ (le_max_left _ _) hq, ← eq a le_rfl]
  exact h.2

/-- The enlarged observation box used for the two exclusions. -/
lemma fast_redraw_rings {Ω : Type*} {N : Ω → Counts} (M : Ω → Bits) {ω : Ω}
    (hω : regular (N ω)) (hn : regular n) (B : Bits) (s ℓ : Time) (i : ℤ) (w k : ℕ) :
    let S := band i ((w : ℝ) + 4 * k)
    let m := countsOf (redraw S s (s + ℓ) (clocksOf N M ω) (fieldOf n B))
    ∀ j ∈ S, ∀ t ∈ Ioc s (s + ℓ), ring n j t ↔ ring m j t :=
  redraw_rings (a := s) (e := s + ℓ) (x := clocksOf N M ω) (field_sites hω (M ω)) hn B
    (band i ((w : ℝ) + 4 * k)) le_self_add

end TetrominoDeposition.Sh.Contacts
