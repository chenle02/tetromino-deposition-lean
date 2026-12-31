/- Le Chen. T:line-variance. Deterministic detection in the ordinary word. Book, Chapter 13. -/
module

public import TetrominoDeposition.LineVariance.SelectedGain.BoxTarget
import TetrominoDeposition.Cell.PowerSegmentStraight
import TetrominoDeposition.Cell.BoxSchedule
import Mathlib.Order.Filter.AtTopBot.Interval

public section

set_option autoImplicit false
set_option maxHeartbeats 1800000

namespace TetrominoDeposition.LineVariance.SelectedGain

open Filter Graphical EveryJar Cell.Competition

theorem detectionFromSearch : DetectionFromSearch := by
  intro paths search maximum law gain T _hT d hd hdT p m n hn b tie meet lists
  -- Both translation of scores and pointwise maximum commute with search.
  have combine (F : WithBot ℤ → WithBot ℤ → WithBot ℤ)
      (bot : F ⊥ ⊥ = ⊥)
      (join : ∀ a b c e, F (max a b) (max c e) = max (F a c) (F b e))
      (inc : ∀ a b c, F (a + c) (b + c) = F a b + c)
      (W : List JarLetter) (P Q : JarBoard) :
      jarSearch (fun x => F (P x) (Q x)) W =
        fun x => F (jarSearch P W x) (jarSearch Q W x) := by
    induction W generalizing P Q with
    | nil => rfl
    | cons z W ih =>
      have best (S : Finset ℤ) :
          jarBest z.2 (fun x => F (P x) (Q x)) z.1 S =
            F (jarBest z.2 P z.1 S) (jarBest z.2 Q z.1 S) := by
        induction S using Finset.induction_on with
        | empty => simp [jarBest, bot]
        | @insert i S hi ihS =>
          unfold jarBest at *
          simp only [Finset.sup_insert, ihS, join, inc]
      have spread : jarSpread z.2 (fun x => F (P x) (Q x)) z.1 =
          fun x => F (jarSpread z.2 P z.1 x) (jarSpread z.2 Q z.1 x) := by
        funext x
        simp only [jarSpread, jarOffer, jarDepart, join, best]
        split <;> simp only [inc, bot]
      change jarSearch (jarSpread z.2 _ z.1) W = _
      rw [spread, ih]
      rfl
  have pair (W : List JarLetter) (y : ℤ) : jarSearch (jarStart d p) W y =
      max (jarSearch (jarPoint 0 0) W y) (jarSearch (jarPoint d p) W y) :=
    congrFun (combine max (max_self _) max_max_max_comm
      (fun a b c => max_add_add_right a b c) W (jarPoint 0 0) (jarPoint d p)) y
  have priced (W : List JarLetter) (y : ℤ) : jarSearch (jarPoint d p) W y =
      jarSearch (jarPoint d 0) W y + (p : WithBot ℤ) := by
    have e : jarPoint d p = fun x => jarPoint d 0 x + (p : WithBot ℤ) := by
      funext x
      unfold jarPoint
      split <;> simp
    rw [e]
    exact congrFun (combine (fun a _ => a + (p : WithBot ℤ)) (WithBot.bot_add _)
      (fun a b _ _ => (max_add_add_right a b _).symm)
      (fun a _ c => add_right_comm a c _) W (jarPoint d 0) (jarPoint d 0)) y
  -- Adding letters increases every score, even off the reached set.
  have sub {U V : List JarLetter} (h : U.Sublist V) (P Q : JarBoard) (le : P ≤ Q) :
      jarSearch P U ≤ jarSearch Q V := by
    induction h generalizing P Q with
    | slnil => exact le
    | cons z h ih =>
      exact ih P (jarSpread z.2 Q z.1) (fun y => (le y).trans (le_max_left _ _))
    | cons_cons z h ih =>
      apply ih (jarSpread z.2 P z.1) (jarSpread z.2 Q z.1)
      intro y
      refine max_le_max (le y) ?_
      unfold jarOffer
      split
      · refine add_le_add ?_ le_rfl
        apply Finset.sup_le
        intro j hj
        exact (add_le_add (le _) le_rfl).trans (Finset.le_sup (f := fun i =>
          Q (z.1 + i) + (jarPeak z.2 i : WithBot ℤ)) hj)
      · exact le_rfl
  let W (q : ℕ) := jarOrdinary (jarBoxLaunches n b T q)
  let box (q : ℕ) := Finset.Icc (-q : ℤ) q
  have read (q : ℕ) : ∃ J, schedule n (box q) 0 T J ∧ jarLetters b J = W q := by
    let _ : NeZero (2*q+2) := ⟨by omega⟩
    obtain ⟨J, hJ, e⟩ := ((law (-q : ℤ) (2*q+2)).1 n hn.1 b T).2
    have ebox : Finset.Ico (-q : ℤ) (-q + ((2*q+2 : ℕ) : ℤ) - 1) = box q := by
      ext a
      simp only [Finset.mem_Ico, box, Finset.mem_Icc]
      omega
    rw [ebox] at hJ
    exact ⟨J, hJ, e⟩
  have nested (q r : ℕ) (qr : q ≤ r) : (W q).Sublist (W r) := by
    obtain ⟨J, hJ, eJ⟩ := read q
    obtain ⟨K, hK, eK⟩ := read r
    let f (z : Key) := decide (z.1 ∈ box q)
    have small : schedule n (box q) 0 T (K.filter f) := by
      refine ⟨fun z => ?_, hK.2.sublist (List.filter_sublist)⟩
      simp only [List.mem_filter, hK.1, f, decide_eq_true_eq, box, Finset.mem_Icc]
      omega
    rw [← eJ, ← eK, hJ.unique small]
    exact List.filter_sublist.map _
  have point (x y : ℤ) : ∀ᶠ q : ℕ in atTop,
      jarSearch (jarPoint y 0) (W q) x = Cell.passage n b 0 T x y := by
    have grow : Tendsto box atTop atTop := Finset.tendsto_Icc_neg
    filter_upwards [grow.eventually (search n hn b 0 T zero_le x y)] with q h
    obtain ⟨J, hJ, e⟩ := read q
    rw [← e]
    exact h J hJ
  have upper (q : ℕ) (y : ℤ) : jarSearch (jarStart d p) (W q) y ≤
      passageBoard n b 0 T d p y := by
    obtain ⟨r, hqr, h0, hd'⟩ := ((eventually_ge_atTop q).and
      ((point y 0).and (point y d))).exists
    refine (sub (nested q r hqr) _ _ le_rfl y).trans ?_
    rw [pair, priced, h0, hd']
    exact le_rfl
  have loc (y i : ℤ) (hi : 0 ≤ i) (hiT : (i : ℝ) ≤ T)
      (hit : Cell.passage n b 0 T y i ≠ ⊥) : |(y : ℝ)| ≤ 401 * (T : ℝ) + 4 := by
    obtain ⟨k, hk, _⟩ := Cell.optimal_weight hn zero_le hit
    have near := Cell.Traced.starts_near hn zero_le (lists.1 i hi hiT) hk
    have realNear : |(y : ℝ) - (i : ℝ)| ≤ 4 * ((⌊100 * (T : ℝ)⌋₊ : ℝ) + 1) := by
      exact_mod_cast near
    have hf := Nat.floor_le (by positivity : 0 ≤ 100 * (T : ℝ))
    have hi' : (0 : ℝ) ≤ i := by exact_mod_cast hi
    rw [abs_le] at realNear ⊢
    constructor <;> linarith
  have support (q : ℕ) (y : ℤ) (h : jarSearch (jarStart d p) (W q) y ≠ ⊥) :
      |(y : ℝ)| ≤ 401 * (T : ℝ) + 4 := by
    by_cases hz : Cell.passage n b 0 T y 0 ≠ ⊥
    · exact loc y 0 le_rfl (by simp) hz
    apply loc y d (by omega) hdT
    intro he
    apply h
    have e := upper q y
    simp only [passageBoard, not_ne_iff.mp hz, he, WithBot.bot_add, max_self] at e
    exact le_bot_iff.mp e
  -- The two selected routes witness the same upper bound at their common input.
  let x := jarAncestor n b true T 0
  have atSource (i : ℤ) : ((lineHeight n b T i : ℤ) : WithBot ℤ) ≤
      Cell.passage n b 0 T (jarAncestor n b true T i) i :=
    Cell.best_weight hn zero_le ⟨_, (((paths n hn b).2 T).1 true).2.2 i |>.2.1⟩
  let H : WithBot ℤ := ((lineHeight n b T 0 : ℤ) : WithBot ℤ)
  have ep : ((lineHeight n b T d : ℤ) : WithBot ℤ) + (p : WithBot ℤ) = H := by
    rw [← WithBot.coe_add]
    unfold jarSlope at tie
    exact congrArg (fun z : ℤ => (z : WithBot ℤ)) (show (lineHeight n b T d : ℤ) + p =
      (lineHeight n b T 0 : ℤ) by omega)
  have top := maximum n hn b T d p
  rw [ep, show ((lineHeight n b T 0 : ℤ) : WithBot ℤ) = H from rfl, max_self] at top
  have below (q : ℕ) (y : ℤ) : jarSearch (jarStart d p) (W q) y ≤ H :=
    (upper q y).trans (top.2 ⟨y, rfl⟩)
  filter_upwards [point x 0, point x d] with q h0 hD
  have hit0 : H ≤ jarSearch (jarPoint 0 0) (W q) x := (atSource 0).trans_eq h0.symm
  have hitD : H ≤ jarSearch (jarPoint d p) (W q) x := by
    rw [priced, hD, ← ep]
    have hx : x = jarAncestor n b true T d := meet
    rw [hx]
    exact add_le_add (atSource d) le_rfl
  have maxBelow := below q x
  rw [pair] at maxBelow
  have left := le_antisymm (le_trans (le_max_left _ _) maxBelow) hit0
  have right := le_antisymm (le_trans (le_max_right _ _) maxBelow) hitD
  have finite := gain.1 d p (W q)
  have eq : (jarTop d p (W q) : WithBot ℤ) = H := by
    apply finite.unique
    exact ⟨⟨x, by rw [pair, left, right, max_self]⟩, by rintro _ ⟨y, rfl⟩; exact below q y⟩
  exact ⟨WithBot.coe_inj.mp eq, left.trans eq.symm, right.trans eq.symm, support q⟩

end TetrominoDeposition.LineVariance.SelectedGain
