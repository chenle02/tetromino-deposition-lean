/-
Le Chen. T:sh-order, I14e. J2 of L:sh-i14. The arrays outside a hole, and equal weights
by B5. Book, Chapter 20. Follows Sh/Swap/{Exterior,Renew} of the square.
-/
module

public import TetrominoDeposition.Sh.UprightCreationTarget
public import TetrominoDeposition.Sh.UprightFirstProof
public import TetrominoDeposition.Sh.Swap.Creation
public import TetrominoDeposition.Exchange.PathShift

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Filter Function
open scoped Classical ENNReal NNReal

namespace TetrominoDeposition.Sh.Upright.Matching

open Shells
open Exchange (Pairs System SameLaunches moveLayer movePath)
open Exchange.Radii (same_iff off_hole)
open Shells.Variables (radius side)

lemma across_same {X Y : Cell.AxisZ} {a b : Layer} {p : History}
    (h : SameLaunches 0 a b X Y) (hp : p.Across X none a b) : p.Across Y none a b := by
  have e (c : Layer) : moveLayer 0 c = c := by simp [moveLayer]
  have e' : movePath 0 p = p := by
    have hs : Exchange.moveStep 0 = id := by
      funext d
      simp [Exchange.moveStep,e]
    simp [movePath,e,hs]
  have := Exchange.movePath_across hp h
  rwa [e',e,e] at this

/-- Two arrays with the shifts u and v against a third one. -/
lemma Shifted.relative {X Y Z : ℤ → Set ℝ} {I : Set ℤ} (h : Shifted X Y I)
    (h' : Shifted X Z I) : Shifted Y Z I := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨b,hb⟩ := h'
  refine ⟨b-a,fun i hi => ?_⟩
  obtain ⟨m,h1,h2⟩ := ha i hi
  obtain ⟨m',h3,h4⟩ := hb i hi
  obtain rfl := h1.unique h3
  exact ⟨m+a,h2,by rwa [show m+a+(b-a) = m+b by ring]⟩

lemma Arrays.relative {V : Windows.Pair} {s u v : System} (hu : Arrays V s u)
    (hv : Arrays V s v) : Arrays V u v :=
  ⟨fun J => (hu.1 J).relative (hv.1 J),hu.2.relative hv.2⟩

variable {t : Swap.Trial} {j : ℕ} {x y : Pairs} {G : Set Pairs}

lemma rest_coe (x : Pairs) (k : Bool) : (original t x k).rest = t.T - (side k x.1).1 := by
  change ((t.T.toNNReal : Graphical.Time) : ℝ) - (side k x.1).1 = _
  rw [time_coe]

lemma launch_away (hx : Pure x) (hy : Pure y) (he : x.1 = y.1) (hg : t.B.Geometry)
    (hs : Exchange.SameOutside (t.B.hole j) (t.viewAt x) (t.viewAt y)) (k : Bool) {s : ℝ}
    (z : Cell.Tag) (h1 : -(side k x.1).1 ≤ s) (h2 : s < (original t x k).rest)
    (h3 : t.B.h * radius j < |s|) :
    Launch (original t x k).axis s z ↔ Launch (original t y k).axis s z := by
  have h0 : 0 < |s| :=
    lt_trans (mul_pos hg.2.2.1.1 (by unfold radius; positivity)) h3
  have h : Exchange.SameOutside (Exchange.Match.hole t.B.S (radius j) t.B.D t.B.h)
      (Exchange.values (t.lenses x)) (Exchange.values (t.lenses y)) := hs
  have e := same_iff.mp h k s z (off_hole h0 h3 _)
  have e' : Launch (side k (t.viewAt x)) s z ↔ Launch (side k (t.viewAt y)) s z := by
    cases k <;> exact e
  refine (sees hx k s z h1 h2).symm.trans (e'.trans (sees hy k s z ?_ ?_))
  · change -(side k y.1).1 ≤ s
    rwa [← he]
  · rw [rest_coe,← he,← rest_coe (t := t)]
    exact h2

/-- The arrays read only the exterior of the hole. -/
lemma arrays_off (op : Exchange.Operations t.M.C t.T G (t.M.swap t.T) (t.M.fill t.T))
    (hi : t.InteriorCuts x) (hx : Pure x) (hy : Pure y) (hg : t.B.Geometry)
    (hf : ∀ v, (patch t j).fill x v = (patch t j).fill y v) (k : Bool) :
    Windows.arrivals (original t x k) (windows t.B j).a =
      Windows.arrivals (original t y k) (windows t.B j).a ∧
    Windows.continuations (original t x k) (windows t.B j).b =
      Windows.continuations (original t y k) (windows t.B j).b := by
  rcases (op.outside (t.B.hole j) x y).mp hf with rfl|⟨_,_,he,hs⟩
  · exact ⟨rfl,rfl⟩
  have hp : 0 < t.B.h * radius j := mul_pos hg.2.2.1.1 (by unfold radius; positivity)
  have hr : (original t y k).rest = (original t x k).rest := by rw [rest_coe,rest_coe,he]
  have hr' : 0 < (original t x k).rest := by rw [rest_coe]; linarith [(hi k).2]
  have hc : (original t y k).cut = (original t x k).cut := congrArg (side k) he.symm
  have h1 : SameLaunches 0 (before (-(original t x k).cut.1)) (windows t.B j).a
      (original t x k).axis (original t y k).axis := by
    intro s i e ha hb
    have a1 : -(side k x.1).1 ≤ s := Prod.Lex.monotone_fst _ _ ha
    have a2 : s < -(t.B.h * radius j) := by
      rcases Prod.Lex.toLex_le_toLex.mp hb with h|h
      · exact h
      · exact absurd h.2 (by simp)
    rw [add_zero]
    exact (launch_away hx hy he hg hs k _ a1 (by linarith)
      (lt_of_lt_of_le (by linarith) (neg_le_abs s))).symm
  have h2 : SameLaunches 0 (windows t.B j).b (before (original t x k).rest)
      (original t x k).axis (original t y k).axis := by
    intro s i e ha hb
    have a1 : t.B.h * radius j < s := by
      rcases Prod.Lex.toLex_le_toLex.mp ha with h|h
      · exact h
      · exact absurd h.2 (by simp)
    have a2 : s < (original t x k).rest := by
      rcases Prod.Lex.toLex_le_toLex.mp hb with h|h
      · exact h
      · exact absurd h.2 (by simp)
    rw [add_zero]
    exact (launch_away hx hy he hg hs k _ (by
      have : 0 < (side k x.1).1 := (hi k).1
      linarith) a2 (lt_of_lt_of_le a1 (le_abs_self s))).symm
  have back {a b : Layer} {X Y : Cell.AxisZ} (h : SameLaunches 0 a b X Y) :
      SameLaunches 0 a b Y X := by
    intro s i e ha hb
    have := h s i e ha hb
    rw [add_zero] at this ⊢
    exact this.symm
  constructor
  · funext J i
    ext v
    simp only [Windows.arrivals,mem_ofPred_eq,hc]
    refine exists_congr fun p => exists_congr fun c => and_congr
      ⟨across_same h1,across_same (back h1)⟩ (and_congr ?_ Iff.rfl)
    simp only [Windows.offer,hc]
    rfl
  · funext i
    ext v
    simp only [Windows.continuations,mem_ofPred_eq,hr]
    exact exists_congr fun p => and_congr_left fun _ => ⟨across_same h2,across_same (back h2)⟩

/-- B5 on one diagonal system. The clocks agree near the cut. -/
lemma same_weight (hc : Windows.Comparison) (hg : t.B.Geometry) (hx : Pure x) (hy : Pure y)
    (hn : t.Near j y x) (hw : ∀ k, Works t j (original t x k)) (hj : y ∈ (patch t j).joint)
    (h : diagonal t j x y) : weights t x = weights t y := by
  funext k
  have hu : Works t j (original t y k) := by simpa only [assigned,ite_true] using (hj k).1 k
  obtain ⟨a1,f1,c1⟩ := hw k
  obtain ⟨a2,f2,c2⟩ := hu
  have hr : (0:ℝ) < radius j := by unfold radius; positivity
  have ha : Windows.Agree (windows t.B j) (original t x k) (original t y k) := by
    intro s i e h1 h2 _
    have b1 : -(t.B.h * radius j) ≤ s := Prod.Lex.monotone_fst _ _ h1
    have b2 : s ≤ t.B.h * radius j := Prod.Lex.monotone_fst _ _ h2
    have hs : |s| ≤ radius j/2 := (abs_le.mpr ⟨b1,b2⟩).trans (by nlinarith [hg.2.2.1.2])
    have key (z : Pairs) (hz : Pure z) (hf : Windows.Fits (windows t.B j) (original t z k)) :
        Launch (side k (t.viewAt z)) s (i,e) ↔ Launch (original t z k).axis s (i,e) := by
      obtain ⟨-,-,h4,-,-,h5⟩ := hf
      refine sees hz k s (i,e) (Prod.Lex.monotone_fst _ _ (h4.trans h1)) ?_
      rcases Prod.Lex.toLex_le_toLex.mp (h2.trans h5) with h|h
      · exact h
      · exact absurd h.2 (by simp)
    exact (key x hx f1).symm.trans ((hn k s (i,e) hs).symm.trans (key y hy f2))
  have e := hc _ _ a1 a2 t.L (windows t.B j) cap_pos f1 f2 c1 c2 ha
    ⟨fun J => offset_of ((h k).1 J),offset_of (h k).2⟩
  exact Prod.ext e.2.1.symm e.2.2.symm

end TetrominoDeposition.Sh.Upright.Matching
