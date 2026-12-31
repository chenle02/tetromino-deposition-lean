/-
Le Chen. There is a right collection of boxes, and systems with the same clocks on the
common region have the same ones. The test at a panel reads the tube of its line on the
earlier panels only, where all added launches come from the boxes of that line. Book, Chapter
16.
-/
module

public import TetrominoDeposition.Shells.Lines.RightTarget
public import TetrominoDeposition.Shells.Lines.SingleAct
public import TetrominoDeposition.Shells.Lines.Boxes

@[expose] public section
noncomputable section

open MeasureTheory Function Set

namespace TetrominoDeposition.Shells.Lines

open Cell (AxisZ Tag)
open Diameter (Region)
open Insertion

variable {I : Type} {read : Reader} {k : Request → Rule} {r : I → Request} {o : I → Origin}

/-- Equal clocks on a region that holds all boxes give equal draws. -/
theorem draw_on (he : Extraction read) (hr : ∀ i, 0 < (r i).band.span)
    (hQ : ∀ i t y, Insertion.Inside (r i).band (o i) t y →
      t ∈ Ioo Q.lo Q.hi ∧ y ∈ Q.sites) {X Y : Clock}
    (h : Agree Q X.1 Y.1) (u : Seeds I) :
    draw read k r o X.1 u = draw read k r o Y.1 u := by
  have hc (i : I) : read (r i).band (o i) X.1 = read (r i).band (o i) Y.1 := by
    have hp := (he (r i).band (hr i)).2 (o i)
    refine Common.proper_ext (hp X.1 X.2).1 (hp Y.1 Y.2).1 fun t z => ?_
    have hg (Z : Clock) : Holds (read (r i).band (o i) Z.1) t z ↔
        Added (o i) (read (r i).band (o i) Z.1) (t+(o i).1) (z.1+(o i).2,z.2) := by
      simp only [Added,add_sub_cancel_right]
    rw [hg X,hg Y,Split.added_read he (hr i) X.2,Split.added_read he (hr i) Y.2]
    refine and_congr_right fun hi => ?_
    exact h _ (Ioo_subset_Icc_self (hQ i _ _ hi).1) _ (hQ i _ _ hi).2
  funext i
  simp only [draw,hc]

/-- The test at the panel n does not change with the levels of the panels from n on. -/
theorem test_early [DecidableEq I] {k₀ K : ℕ} {pick : Datum → ℕ → Bool → I}
    {a s v w g d t : ℝ} {y : Datum → ℕ → ℤ} {T : Datum → ℕ → ℝ} {X : Clock}
    {l : Fin k₀ → Datum} {u : Seeds I} (hp : Placed K pick a s w g d t r o l)
    (ha : ∀ e : Fin k₀ → Fin K → Bool, Applies read k r o (picked pick l e) X.1 u)
    {e e' : Fin k₀ → Fin K → Bool} {n : ℕ}
    (h : ∀ i (m : Fin K), (m:ℕ) < n → e i m = e' i m) (i : Fin k₀)
    (ht : Test a s v w g d t y T (l i) n (act read k r o X (u,picked pick l e)).1) :
    Test a s v w g d t y T (l i) n (act read k r o X (u,picked pick l e')).1 := by
  -- one direction for the added launches
  have key {e e' : Fin k₀ → Fin K → Bool} (h : ∀ i (m : Fin K), (m:ℕ) < n → e i m = e' i m)
      {m : ℕ} (hm : m < n) {x : ℝ} (hx : x ∈ Icc (a+m*s) (a+m*s+s)) {z : Tag}
      (hz : z.1 ∈ tube w g d t (l i) m)
      (hl : Launch (act read k r o X (u,picked pick l e)).1 x z) :
      Launch (act read k r o X (u,picked pick l e')).1 x z := by
    rw [(ha e).act,((ha e).adds X.2).2.2] at hl
    rw [(ha e').act,((ha e').adds X.2).2.2]
    refine hl.imp id ?_
    rintro ⟨j,hj,hd⟩
    have hin := (((ha e).adds X.2).2.1 j hj x z hd).2
    obtain ⟨⟨i',m'⟩,-,rfl⟩ := Finset.mem_image.mp hj
    obtain ⟨hx',hoff⟩ := hp i' m' m'.2 (e i' m') x z.1 hin
    have hs : 0 < s := by linarith [hx'.1,hx'.2]
    have em : m = m' := panel_unique hs hx'.1 hx'.2 hx.1 hx.2
    have ei : i = i' := by
      by_contra hne
      exact hoff i hne (em ▸ hz)
    subst ei
    refine ⟨_,?_,hd⟩
    rw [show e i m' = e' i m' from h i m' (em ▸ hm)]
    exact Finset.mem_image.mpr ⟨(i,m'),Finset.mem_univ _,rfl⟩
  exact reach_agree (fun m hm x hx z hz =>
    ⟨key h hm hx hz,key (fun i m hm => (h i m hm).symm) hm hx hz⟩) ht

theorem rightExists : RightExists := by
  intro I _ _ k₀ K pick a s v w g d t y T read k r o X l u _ hp ha
  classical
  have step : ∀ m ≤ K, ∃ e : Fin k₀ → Fin K → Bool, ∀ i (n : Fin K), (n:ℕ) < m →
      (e i n = true ↔
        Test a s v w g d t y T (l i) n (act read k r o X (u,picked pick l e)).1) := by
    intro m
    induction m with
    | zero => exact fun _ => ⟨fun _ _ => false,fun _ _ h => (Nat.not_lt_zero _ h).elim⟩
    | succ m ih =>
      intro hm
      obtain ⟨e,he⟩ := ih (Nat.le_of_succ_le hm)
      let e' : Fin k₀ → Fin K → Bool := fun i n => if (n:ℕ) < m then e i n else
        decide (Test a s v w g d t y T (l i) n (act read k r o X (u,picked pick l e)).1)
      have h₁ : ∀ i (n : Fin K), (n:ℕ) < m → e i n = e' i n := fun i n hn =>
        (ite_eq_left hn).symm
      refine ⟨e',fun i n hn => ?_⟩
      have hle : (n:ℕ) ≤ m := Nat.lt_succ_iff.mp hn
      have h₂ : Test a s v w g d t y T (l i) n (act read k r o X (u,picked pick l e)).1 ↔
          Test a s v w g d t y T (l i) n (act read k r o X (u,picked pick l e')).1 :=
        ⟨test_early hp ha (fun i j hj => h₁ i j (hj.trans_le hle)) i,
          test_early hp ha (fun i j hj => (h₁ i j (hj.trans_le hle)).symm) i⟩
      rw [← h₂]
      by_cases hlt : (n:ℕ) < m
      · rw [← h₁ i n hlt]
        exact he i n hlt
      · rw [show e' i n = _ from ite_eq_right hlt,decide_eq_true_iff]
  obtain ⟨e,he⟩ := step K le_rfl
  exact ⟨_,e,rfl,fun i n => he i n n.2⟩

theorem rightShared : RightShared := by
  intro I _ _ k₀ K pick a s v w g d t y T read k r o Q X Y l u J hs he hr hQ hlo hhi hJ h hX hY
  have hd := draw_on (k := k) he hr hQ h u
  have hl (x : ℝ) (hx : x ∈ Icc Q.lo Q.hi) (z : Tag) (hz : z.1 ∈ Q.sites) :
      Launch (act read k r o X (u,J)).1 x z ↔ Launch (act read k r o Y (u,J)).1 x z := by
    rw [hX.act,hY.act,(hX.adds X.2).2.2,(hY.adds Y.2).2.2,h x hx z hz,hd]
  refine exists_congr fun e => and_congr_right fun _ => forall_congr' fun i =>
    forall_congr' fun n => iff_congr Iff.rfl ?_
  have ht (m : ℕ) (hm : m < n) (x : ℝ) (hx : x ∈ Icc (a+m*s) (a+m*s+s)) :
      x ∈ Icc Q.lo Q.hi := by
    have h₁ : (m:ℝ)+1 ≤ K := by exact_mod_cast (Nat.succ_le_of_lt hm).trans n.2.le
    have h₂ := mul_le_mul_of_nonneg_right h₁ hs
    have h₃ : 0 ≤ (m:ℝ)*s := by positivity
    exact ⟨by linarith [hx.1],by linarith [hx.2]⟩
  exact ⟨reach_agree fun m hm x hx z hz => hl x (ht m hm x hx) z (hJ i m (hm.trans n.2) hz),
    reach_agree fun m hm x hx z hz => (hl x (ht m hm x hx) z (hJ i m (hm.trans n.2) hz)).symm⟩

end TetrominoDeposition.Shells.Lines
