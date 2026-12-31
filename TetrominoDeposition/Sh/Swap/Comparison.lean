/- Le Chen. J1–J3. Agreement on the inside of a cylinder entails equality of both weights. -/
module

public import TetrominoDeposition.Sh.Swap.Records
public import TetrominoDeposition.Exchange.Radii.Windows
public import TetrominoDeposition.Exchange.Radii.Shell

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

variable {t : Trial} {j : ℕ} {x : Pairs} {G : Set Pairs}
  {s u : Vacancy.Trial}

def pair (s : Vacancy.Trial) (L : ℝ) :=
  (Vacancy.capped s.n s.T s.A s.B s.o L,Vacancy.Y s.n s.T s.A s.B s.o)

lemma local_weight (hl : 1 ≤ t.L) (hs : t.Works j s) (hu : t.Works j u)
    (ha : Arrays (t.B.windows j) s u)
    (he : ∀ r i, (t.B.windows j).lo ≤ Shells.before r → after r ≤ (t.B.windows j).hi →
      (r,i) ∈ (t.B.windows j).region → (s.launchAt r i ↔ u.launchAt r i)) :
    pair s t.L = pair u t.L := by
  have h : (t.B.windows j).Agree s u := by
    refine ⟨he,fun k => ?_,?_⟩
    · obtain ⟨a,ea⟩ := ha.1 k
      exact ⟨a,fun i hi => (ea i hi).2⟩
    obtain ⟨a,ea⟩ := ha.2
    exact ⟨a,fun i hi => (ea i hi).2⟩
  have hh := anchorVacancyWindows.2 s u hs.1 hu.1 t.L hl _ hs.2.2.1 hu.2.2.1
    hs.2.2.2 hu.2.2.2 h
  exact Prod.ext hh.2.1 (hh.2.2 (iff_of_true hs.2.1 hu.2.1))

lemma launch_view (k : Bool) (hv : (t.original x k).Valid) (hq : (t.original x k).Quiet)
    {r : ℝ} (hr : r ≤ ((t.original x k).rest : ℝ)) (i : ℤ) :
    (t.original x k).launchAt r i ↔ Launch (side k (t.viewAt x)) r (i,true) := by
  let o := side k x.1
  have ho : o.1 ∈ Ioo 0 (t.T.toNNReal : ℝ) := hv.2.2
  have ht : 0 ≤ t.T := by
    by_contra! h
    rw [Real.toNNReal_of_nonpos h.le,NNReal.coe_zero] at ho
    exact (lt_irrefl _ (ho.1.trans ho.2))
  rw [Real.coe_toNNReal _ ht] at ho
  have hrest : ((t.original x k).rest : ℝ) = t.T - o.1 := by
    change ((t.T.toNNReal - o.1.toNNReal : Time) : ℝ) = _
    rw [NNReal.coe_sub (Real.toNNReal_mono ho.2.le),Real.coe_toNNReal _ ht,
      Real.coe_toNNReal _ ho.1.le]
  have e : side k (t.viewAt x) = t.M.C (o.1 - t.T) o.2 (side k x.2).1 := by cases k <;> rfl
  rw [e,(t.M.translates _ _ _ (side k x.2).2).2,true_launch _ _ (by linarith)]
  by_cases h : r = 0
  · subst r
    simp only [ne_eq,not_true_eq_false,false_and,iff_false,Vacancy.Trial.launchAt,sub_zero,
      Real.toNNReal_coe]
    exact hq _
  rw [and_iff_right h, show -(r + (o.1 - t.T)) = ((t.original x k).rest : ℝ) - r by linarith,
    add_comm i o.2]
  rfl

lemma launch_assigned (op : Operations t.M.C t.T G (t.M.swap t.T) (t.M.fill t.T))
    (hx : x ∈ G) (k l : Bool) (hs : t.Works j (t.assigned j x k l))
    {r : ℝ} {i : ℤ} (hl : (t.B.windows j).lo ≤ Shells.before r)
    (hh : after r ≤ (t.B.windows j).hi) (hi : (r,i) ∈ (t.B.windows j).region)
    (hg : t.B.Geometry) :
    (t.assigned j x k l).launchAt r i ↔ Launch (side l (t.viewAt x)) r (i,true) := by
  let y := if k = l then x else t.M.swap t.T (t.B.box j) x
  have hr : r ≤ ((t.original y k).rest : ℝ) := by
    have e := ((Vacancy.SquareWindows.place_le (t.original y k)).mpr hh).trans hs.2.2.1.2.2.2.2.2
    have b : r - ((t.original y k).rest : ℝ) ≤ -((0 : Time) : ℝ) :=
      Prod.Lex.monotone_fst _ _ e
    simpa using b
  refine (launch_view (x := y) (t := t) k hs.1 hs.2.1 hr i).trans ?_
  have ht : |r| ≤ radius j := by
    have h1 : -(t.B.h * radius j) ≤ r := Prod.Lex.monotone_fst _ _ hl
    have h2 : r ≤ t.B.h * radius j := Prod.Lex.monotone_fst _ _ hh
    exact (abs_le.mpr ⟨h1,h2⟩).trans (mul_le_of_le_one_left (by unfold radius; positivity)
      (by linarith [hg.2.2.1.2]))
  have hp : |(i:ℝ)| ≤ t.B.D * t.B.S.W (radius j) := by
    change |(i:ℝ)| < t.B.D / 2 * t.B.S.W (radius j) at hi
    linarith [abs_nonneg (i:ℝ)]
  have ev : side k (t.viewAt y) =
      Match.assigned t.B.S (radius j) t.B.D (t.viewAt x) k l := by
    unfold y Match.assigned
    split
    · rfl
    · exact congrArg (side k) (op.swap_good _ _ hx).2
  rw [ev]
  exact Radii.assigned_inside t.M.translates op hx k l ht hp

lemma agree (op : Operations t.M.C t.T G (t.M.swap t.T) (t.M.fill t.T))
    (hx : x ∈ G) (hg : t.B.Geometry) (hl : 1 ≤ t.L) (l : Bool) (ha : t.aligned j x l) :
    (t.patch j).value x false l = (t.patch j).value x true l := by
  have e : ∀ k, (t.patch j).value x k l = pair (t.assigned j x k l) t.L := by
    intro k
    unfold patch Radii.radius Radii.value assigned
    dsimp only
    split <;> rfl
  rw [e,e]
  exact (local_weight hl (ha.1 true) (ha.1 false) ha.2 (fun _ _ h₁ h₂ h₃ =>
    (launch_assigned op hx true l (ha.1 true) h₁ h₂ h₃ hg).trans
      (launch_assigned op hx false l (ha.1 false) h₁ h₂ h₃ hg).symm)).symm

end Trial

end TetrominoDeposition.Sh.Swap
