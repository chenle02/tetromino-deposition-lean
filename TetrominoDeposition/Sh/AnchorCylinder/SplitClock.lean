/- Le Chen. Square V.3. Book, Chapter 20. -/
module

public import TetrominoDeposition.Sh.AnchorCylinder.Table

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

variable {m f : Counts} {s t : ℝ}

/-- The whole closed interval, including any launches at its ends,
comes from the middle sample. Both exterior windows are open there. -/
def Splice (n m f : Counts) (s t : ℝ) :=
  good n ∧ good m ∧ good f ∧
  ∀ i u, ring n i u ↔ if -(u:ℝ) ∈ Icc s t then ring f i u else ring m i u

lemma move_path (hn : good n) (hm : good m) (hp : path n a b p) (hb : b ≤ post 0)
    (he : ∀ u, a ≤ pre u → post u ≤ b → ∀ i, ring n i u ↔ ring m i u) :
    path m a b p := by
  have ha : IsLayer none a := hp.2.1 ▸ hp.1.1
  have hb' : IsLayer none b := hp.2.2 ▸ hp.1.2.1
  have hab := hp.2.1.symm.trans_le (hp.1.2.2.1.trans_eq hp.2.2)
  exact transfer hn.1 hm.1 ⟨ha,hb',hab,hb⟩ hp fun u hl hu => he u hl hu _

lemma path_congr (hn : good n) (hm : good m) (hb : b ≤ post 0)
    (he : ∀ u, a ≤ pre u → post u ≤ b → ∀ i, ring n i u ↔ ring m i u) :
    path n a b p ↔ path m a b p :=
  ⟨fun h => move_path hn hm h hb he,
    fun h => move_path hm hn h hb fun u hl hu i => (he u hl hu i).symm⟩

lemma Splice.middle (h : Splice n m f s t) (ht : t ≤ 0) :
    path n (before s) (after t) p ↔ path f (before s) (after t) p := by
  have hb : after t ≤ post 0 := by
    simp only [post,NNReal.coe_zero,neg_zero]
    rcases ht.eq_or_lt with rfl|hh
    · exact le_rfl
    exact Prod.Lex.le_iff.mpr (.inl hh)
  apply path_congr h.1 h.2.2.1 hb
  intro u hl hu i
  have hi : -(u:ℝ) ∈ Icc s t :=
    ⟨Prod.Lex.monotone_fst _ _ hl,Prod.Lex.monotone_fst _ _ hu⟩
  rw [h.2.2.2,ite_eq_left hi]

lemma Splice.front (h : Splice n m f s t) (hs : s ≤ 0) :
    path n a (before s) p ↔ path m a (before s) p := by
  have hb : before s ≤ post 0 := by
    simp only [post,NNReal.coe_zero,neg_zero]
    rcases hs.eq_or_lt with rfl|hh
    · exact Prod.Lex.le_iff.mpr (.inr ⟨rfl,Fin.zero_le _⟩)
    exact Prod.Lex.le_iff.mpr (.inl hh)
  apply path_congr h.1 h.2.1 hb
  intro u _ hu i
  have hi : -(u:ℝ) ∉ Icc s t := by
    intro hi
    rcases hi.1.eq_or_lt with rfl|hh
    · exact (pre_lt_post (-(u:ℝ))).not_ge hu
    exact hh.not_ge (Prod.Lex.monotone_fst _ _ hu)
  rw [h.2.2.2,ite_eq_right hi]

lemma Splice.back (h : Splice n m f s t) (hb : b ≤ post 0) :
    path n (after t) b p ↔ path m (after t) b p := by
  apply path_congr h.1 h.2.1 hb
  intro u hl _ i
  have hi : -(u:ℝ) ∉ Icc s t := by
    intro hi
    rcases hi.2.eq_or_lt with rfl|hh
    · exact (pre_lt_post (-(u:ℝ))).not_ge hl
    exact hh.not_ge (Prod.Lex.monotone_fst _ _ hl)
  rw [h.2.2.2,ite_eq_right hi]

lemma Splice.price_eq (h : Splice n m f s t) (hs : s ≤ 0) :
    price Q n J (before s) (after t) = price Q m J (before s) (after t) := by
  have he (x y : ℤ) : outside Q n J (before s) (after t) x y =
      outside Q m J (before s) (after t) x y := by
    unfold outside
    simp only [h.front hs,h.back le_rfl]
  unfold price
  simp only [he]

end LocalPrice

end TetrominoDeposition.Sh.AnchorCylinder
