/- Le Chen. J1–J3. The incoming and outgoing arrays ignore the interior of their own hole. -/
module

public import TetrominoDeposition.Sh.Swap.Exact
public import TetrominoDeposition.Exchange.WindowsReads

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory Set Filter Function
open scoped Classical ENNReal NNReal

namespace TetrominoDeposition.Sh.Swap

open Graphical Shells Anchor Exchange
open Shells.Variables (Scales radius side)

namespace Trial

variable {t : Trial} {j : ℕ} {x y : Pairs} {G : Set Pairs}

def InteriorCuts (t : Trial) (x : Pairs) : Prop :=
  ∀ k, (side k x.1).1 ∈ Ioo 0 t.T

lemma rest_eq (hx : t.InteriorCuts x) (k : Bool) :
    ((t.original x k).rest : ℝ) = t.T - (side k x.1).1 := by
  obtain ⟨h1,h2⟩ := hx k
  change ((t.T.toNNReal - (side k x.1).1.toNNReal : Time) : ℝ) = _
  rw [NNReal.coe_sub (Real.toNNReal_mono h2.le),Real.coe_toNNReal _ (h1.trans h2).le,
    Real.coe_toNNReal _ h1.le]

lemma ordinary_view (hx : t.InteriorCuts x) (k : Bool) (s : Time) (i : ℤ)
    (hne : ((t.original x k).rest : ℝ) - s ≠ 0) :
    ring (counts (side k x.2)) i s ↔
      Launch (side k (t.viewAt x)) (((t.original x k).rest : ℝ) - s)
        (i - (side k x.1).2,true) := by
  have e : side k (t.viewAt x) =
      t.M.C ((side k x.1).1 - t.T) (side k x.1).2 (side k x.2).1 := by cases k <;> rfl
  rw [e,(t.M.translates _ _ _ (side k x.2).2).2,and_iff_right hne,sub_add_cancel,
    show ((t.original x k).rest : ℝ) - s + ((side k x.1).1 - t.T) = -(s : ℝ) by
      rw [rest_eq hx]; ring]
  have h := true_launch (side k x.2) i (neg_nonpos.mpr s.2)
  erw [neg_neg,Real.toNNReal_coe] at h
  exact h.symm

lemma away (hx : t.InteriorCuts x) (he : x.1 = y.1) (hg : t.B.Geometry)
    (hs : SameOutside (t.B.hole j) (t.viewAt x) (t.viewAt y))
    (k : Bool) (s : Time) (i : ℤ)
    (ha : t.B.h * radius j < |((t.original x k).rest : ℝ) - s|) :
    ring (counts (side k x.2)) i s ↔ ring (counts (side k y.2)) i s := by
  have hy : t.InteriorCuts y := fun k => by rw [← he]; exact hx k
  have h0 : 0 < |((t.original x k).rest : ℝ) - s| :=
    lt_trans (mul_pos hg.2.2.1.1 (by unfold radius; positivity)) ha
  have hn := abs_pos.mp h0
  have er : (t.original y k).rest = (t.original x k).rest := by
    simp only [original,Vacancy.Trial.rest,he]
  rw [ordinary_view hx k s i hn,ordinary_view hy k s i (by rw [er]; exact hn),er,← he]
  have h : SameOutside (Match.hole t.B.S (radius j) t.B.D t.B.h)
      (values (t.lenses x)) (values (t.lenses y)) := hs
  have z := Radii.same_iff.mp h k _ (i - (side k x.1).2,true) (Radii.off_hole h0 ha _)
  cases k <;> exact z

lemma path_cover {n m : Counts} {a b : Layer} {p : History}
    (hn : regular n) (hm : regular m) (hb : b ≤ post 0)
    (h : ∀ s i, a ≤ pre s → post s ≤ b → (ring n i s ↔ ring m i s))
    (hp : path n a b p) : path m a b p := by
  obtain ⟨⟨f,l,u,o,h1,h2⟩,rfl,rfl⟩ := hp
  refine ⟨⟨f,l,u,o,?_,?_⟩,rfl,rfl⟩
  · intro d hd
    obtain ⟨ha,he,c,hc,hr⟩ := h1 d hd
    obtain ⟨s,hs,rfl,eq,eq'⟩ := (Anchor.required hn (he.trans hb)).mp hr
    exact ⟨ha,he,_,hc,(Anchor.required hm (he.trans hb)).mpr
      ⟨s,(h s _ hc (eq.symm.trans_le he)).mp hs,rfl,eq,eq'⟩⟩
  intro c d z hc hd hr
  obtain ⟨s,hs,rfl,rfl,rfl⟩ := (Anchor.required hm (hd.trans hb)).mp hr
  exact h2 _ _ _ hc hd ((Anchor.required hn (hd.trans hb)).mpr
    ⟨s,(h s _ hc hd).mpr hs,rfl,rfl,rfl⟩)

lemma path_away (hx : t.InteriorCuts x) (he : x.1 = y.1) (hg : t.B.Geometry)
    (hs : SameOutside (t.B.hole j) (t.viewAt x) (t.viewAt y)) (k : Bool)
    {a b : Layer} (hb : b ≤ post 0)
    (hf : b = (t.original x k).place (t.B.windows j).lo ∨
      a = (t.original x k).place (t.B.windows j).hi) (p : History) :
    path (counts (side k x.2)) a b p ↔ path (counts (side k y.2)) a b p := by
  have h (s : Time) (i : ℤ) (h1 : a ≤ pre s) (h2 : post s ≤ b) :=
    away hx he hg hs k s i (by
      rcases hf with rfl|rfl
      · have e : -(s : ℝ) < -(t.B.h * radius j) - ((t.original x k).rest : ℝ) :=
          Windows.after_before.mp h2
        exact lt_of_lt_of_le (by linarith) (neg_le_abs (((t.original x k).rest : ℝ) - s))
      · have e : t.B.h * radius j - ((t.original x k).rest : ℝ) < -(s : ℝ) :=
          Windows.after_before.mp h1
        exact lt_of_lt_of_le (by linarith) (le_abs_self (((t.original x k).rest : ℝ) - s)))
  exact ⟨path_cover (regular_counts _) (regular_counts _) hb h,
    path_cover (regular_counts _) (regular_counts _) hb (fun s i a b => (h s i a b).symm)⟩

lemma arrays_off (op : Operations t.M.C t.T G (t.M.swap t.T) (t.M.fill t.T))
    (hx : t.InteriorCuts x) (hg : t.B.Geometry)
    (hf : ∀ v, (t.patch j).fill x v = (t.patch j).fill y v) (k : Bool) :
    (t.original x k).entry (t.B.windows j).lo = (t.original y k).entry (t.B.windows j).lo ∧
    (t.original x k).exit (t.B.windows j).hi = (t.original y k).exit (t.B.windows j).hi := by
  rcases (op.outside (t.B.hole j) x y).mp hf with rfl|⟨_,_,he,hs⟩
  · exact ⟨rfl,rfl⟩
  have hl : (t.original x k).place (t.B.windows j).lo ≤ post 0 := by
    have hp : 0 < t.B.h * radius j := mul_pos hg.2.2.1.1 (by unfold radius; positivity)
    apply Prod.Lex.toLex_le_toLex.mpr
    exact .inl (show -(t.B.h * radius j) - ((t.original x k).rest : ℝ) < -((0:Time) : ℝ)
      from by simp only [NNReal.coe_zero]; linarith [NNReal.coe_nonneg (t.original x k).rest])
  have e1 := path_away hx he hg hs k (a := pre t.T.toNNReal) hl (.inl rfl)
  have e2 := path_away hx he hg hs k (a := (t.original x k).place (t.B.windows j).hi)
    (b := post 0) le_rfl (.inr rfl)
  constructor
  · funext J i
    unfold Vacancy.Trial.entry Anchor.arrival
    congr 1
    ext v
    simp only [mem_ofPred_eq,original,Vacancy.Trial.cls,Vacancy.Trial.place,
      Vacancy.Trial.rest,← he] at e1 ⊢
    simp only [e1]
  funext i
  unfold Vacancy.Trial.exit Anchor.continuation
  congr 1
  ext v
  simp only [mem_ofPred_eq,original,Vacancy.Trial.place,Vacancy.Trial.rest,← he] at e2 ⊢
  simp only [e2]

end Trial

end TetrominoDeposition.Sh.Swap
