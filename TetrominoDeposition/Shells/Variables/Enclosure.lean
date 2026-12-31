/-
Le Chen. Nested intervals preserving specified layers. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Variables.Ordinary

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells.Variables

open Cell (AxisZ)
variable {D : Setup} {X : AxisZ} {o : ZeroOption} {p : History}
  {j : ℕ} {T A B R M h u c : ℝ} {a b d : Layer} {i x y : ℤ}
variable {l r e : Layer} {s t U : ℝ} {F : ℝ → ℝ}

structure Core (p : History) (o : ZeroOption) (l r : Layer) : Prop where
  left : p.On o l
  right : p.On o r
  le : l ≤ r

structure Around (p : History) (o : ZeroOption) (l r a b : Layer) : Prop where
  left : p.On o a
  right : p.On o b
  lo : a ≤ l
  hi : r ≤ b

lemma Core.full (h : Core p o l r) (hp : p.Valid X o) : Around p o l r p.first p.last :=
  ⟨on_first hp,on_last hp,h.left.2.1,h.right.2.2⟩

lemma Around.le (h : Around p o l r a b) (g : Core p o l r) : a ≤ b :=
  h.lo.trans (g.le.trans h.hi)

lemma Around.on (h : Around p o l r a b) (hd : p.On o d) (hd' : d ∈ Icc l r) :
    (p.restrict a b).On o d :=
  ⟨hd.1,h.lo.trans hd'.1,hd'.2.trans h.hi⟩

lemma layer_interpolate (ha : p.On o a) (hb : p.On o b) (h : a ≤ b)
    (hl : time a ≤ t) (hr : t ≤ time b) :
    ∃ d, p.On o d ∧ d ∈ Icc a b ∧ time d = t := by
  rcases hl.eq_or_lt with he|hlt
  · exact ⟨a,ha,⟨le_rfl,h⟩,he⟩
  rcases hr.eq_or_lt with he|hrt
  · exact ⟨b,hb,⟨h,le_rfl⟩,he.symm⟩
  have h1 := (earlier (b:=before t) hlt).le
  have h2 := (earlier (a:=before t) hrt).le
  exact ⟨before t,on_middle ha hb (before_layer _ _) h1 h2,⟨h1,h2⟩,rfl⟩

lemma Around.inside (h : Around p o l r a b) (g : Core p o l r)
    (lo : elapsed l r ≤ t) (hi : t ≤ elapsed a b) :
    ∃ d e, Around p o l r d e ∧ a ≤ d ∧ e ≤ b ∧ elapsed d e = t := by
  let z := max (time a) (time r - t)
  have h1 : z ≤ time l := max_le (time_mono h.lo) (sub_le_comm.mp lo)
  have h2 : z ≤ time b - t := max_le (le_sub_comm.mp hi)
    (sub_le_sub (time_mono h.hi) le_rfl)
  obtain ⟨d,hd,hda,hdt⟩ := layer_interpolate h.left g.left h.lo (le_max_left _ _) h1
  obtain ⟨e,he,heb,het⟩ := layer_interpolate g.right h.right h.hi
    (show time r ≤ z + t from sub_le_iff_le_add.mp (le_max_right _ _)) (le_sub_iff_add_le.mp h2)
  exact ⟨d,e,⟨hd,he,hda.2,heb.1⟩,hda.1,heb.2,by rw [elapsed,hdt,het,add_sub_cancel_left]⟩

end TetrominoDeposition.Shells.Variables
