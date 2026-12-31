/- Le Chen. R2. Regular radii. Book, Chapter 20. -/
module

public import TetrominoDeposition.Sh.AnchorShellsTarget
public import TetrominoDeposition.Sh.Refill.Rounded

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory Set Filter Function
open scoped NNReal ENNReal Classical Topology

namespace TetrominoDeposition.Sh.Refill
open Graphical Shells Anchor Exchange Cuts
open Shells.Variables (Scales radius)
universe u v

variable {d : Data} {S : Scales} {m : Counts} {o z : Cut} {v r L D D₀ Z δ η : ℝ}
  {p : Bool → History}

/-- Move a band to floor(t) without changing its spatial coordinate. -/
lemma widen_band {a : Layer} {u R R' : ℝ} {t : ℝ} (ha : band d t R a)
    (ht : |u-t| ≤ 1) (h : R+1 ≤ R') : band d u R' a := by
  rw [abs_sub_comm] at ht
  exact ⟨ha.1,(abs_sub_le _ t _).trans ((add_le_add ha.2 ht).trans h)⟩

lemma face_at (ht : 0 < o.1) (hT : o.1 ≤ (d.T:ℝ)) :
    band d o.1 0 (Vacancy.face d.T o.1.toNNReal) := by
  unfold Vacancy.face
  rw [ite_eq_right (Real.toNNReal_pos.mpr ht).ne']
  refine ⟨.inr (.inl rfl),?_⟩
  change |-(↑(d.T-o.1.toNNReal):ℝ)+d.T-o.1| ≤ 0
  rw [NNReal.coe_sub (Real.toNNReal_le_iff_le_coe.mpr hT),Real.coe_toNNReal _ ht.le]
  rw [abs_le]; constructor <;> linarith

lemma witness_near (hw : Witness d m o L p) (hL : L ≤ S.B r) (hW : 1 ≤ S.W r)
    (j : Bool) : d.nearWinner m (listOf d j) (S.B r) (p j) ∧
      |((p j).site (Vacancy.face d.T o.1.toNNReal):ℝ) - o.2| ≤ S.W r := by
  have h : ∃ i, Vacancy.Through m d.T (listOf d j) (Vacancy.face d.T o.1.toNNReal) i L
      (p j) ∧ |(i:ℝ)-o.2| ≤ S.W r := by
    cases j
    · exact ⟨_,hw.2.1,by simpa using hW⟩
    · exact ⟨_,hw.1,by simp; linarith⟩
  obtain ⟨i,⟨hp,hi,k,hk,_,_,ha,hb⟩,hh⟩ := h
  exact ⟨⟨hp,_,⟨k,hk,rfl⟩,ha,hb.trans hL⟩,by rw [hi];exact hh⟩

lemma original_of_long {u : ℝ} (hu : |u-o.1| ≤ 1)
    (hr : 16 ≤ r) (hW : 1 ≤ S.W r) (hL : L ≤ S.B r)
    (ht : 60*r ≤ o.1) (hT : o.1+60*r ≤ d.T)
    (hw : Witness d m o L p)
    (hl : AnchorShell.Long d m (u,o.2) v (S.W r) (S.B r) r (max 1 D₀) Z δ η) :
    (boxAt d S D o r).Original o m v D₀ Z δ η p := by
  have hj (j : Bool) : listOf d j ∈ ({d.A,d.right} : Set Sources) := by
    cases j <;> simp [listOf]
  let c := Vacancy.face d.T o.1.toNNReal
  have h₀ : band d o.1 0 c := face_at (by linarith) (by linarith)
  have h₁ : band d u (9*r) c := widen_band h₀ hu (by linarith)
  have hsame : |o.1-(centre S o r).1| ≤ r/8 ∧ |(o.2:ℝ)-(centre S o r).2| ≤ S.W r :=
    distances o hr hW
  simp only [Box.Original,boxAt]
  refine ⟨hsame.1,hsame.2,ht,hT,?_,?_⟩
  · intro j
    obtain ⟨hn,hi⟩ := witness_near hw hL hW j
    have he := hl _ (hj j) _ hn ⟨c,h₁,hi.trans
      (le_mul_of_one_le_left (by linarith : 0 ≤ S.W r) (le_max_left 1 D₀))⟩
    exact ⟨fun a ha => he.1 a (widen_band ha hu (by linarith)),fun a b ha hb hab =>
      (he.2 a b (widen_band ha hu (by linarith)) (widen_band hb hu (by linarith)) hab).1⟩
  intro j q hn hc a b ha hb hab
  have hw' := hc c ⟨h₀.1,h₀.2.trans (by linarith)⟩
  have he := (hl _ (hj j) _ hn ⟨c,h₁,hw'.trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (by change 0 ≤ S.W r; linarith))⟩).2
  have ha' := widen_band ha hu (show 6.5*r+1 ≤ 56*r by linarith)
  have hb' := widen_band hb hu (show 6.5*r+1 ≤ 56*r by linarith)
  rcases le_total a b with h|h
  · rw [abs_sub_comm]
    exact (he a b ha' hb' h).2 (by linarith [(abs_le.mp hab).1])
  exact (he b a hb' ha' h).2 (abs_le.mp hab).2

end TetrominoDeposition.Sh.Refill
