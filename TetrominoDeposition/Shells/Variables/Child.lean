/-
Le Chen. Carry a visit through a contraction of the time interval. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Variables.Enclosure

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells.Variables

open Cell (AxisZ)
variable {D : Setup} {X : AxisZ} {o : ZeroOption} {p : History}
  {j : ℕ} {T A B R M h u c : ℝ} {a b d : Layer} {i x y : ℤ}
variable {l r e : Layer} {s t U : ℝ} {F : ℝ → ℝ}

/-- At an endpoint of a very short interval the visit need not fall
in the smaller box used for the first bound on a long path. -/
abbrev WideVisit (D : Setup) (T A : ℝ) (o : ZeroOption) (p : History) :=
  Anchor p o (A^(D.N-2)*D.S.W T)

namespace Step
variable (f : Step D j X o T A p)
include f

lemma wide (hv : WideVisit D T A o p) : Box p o (A^(D.N-1)*D.S.W T) := by
  obtain ⟨a,ha,hx⟩ := hv
  have pr := f.limited f.small f.pace f.length f.eff
  intro b hb
  apply from_anchor hx (f.slice_jump f.valid f.fit f.box pr ha hb)
  have g : D.k + 2 ≤ D.N := D.gap
  rw [← add_mul,show D.N-1 = D.N-2+1 by omega,pow_succ]
  apply mul_le_mul_of_nonneg_right _ f.hW.le
  have hn := f.A_one (D.N-2)
  linarith only [hn,mul_le_mul_of_nonneg_right f.margin (zero_le_one.trans hn),
    mul_le_mul_of_nonneg_left (f.A_power (by omega : D.k ≤ D.N-2)) D.C_pos.le]

lemma transfer (hv : WideVisit D T A o p) (g : Frame D j X t B)
    (h : D.J*t = T) (hA : A ≤ 2*B) (hB : 2^(D.N-1)*D.J ≤ B) :
    Framed D t B o p := by
  apply (f.wide hv).mono
  have h1 := mul_le_mul (pow_le_pow_left₀ f.hA0.le hA (D.N-1))
    (D.adjacent g.ht h).2.2.1 f.hW.le (by have := g.hA0; positivity)
  refine h1.trans ?_
  calc (2*B)^(D.N-1)*(D.J*D.S.W t)
      = (2^(D.N-1)*D.J)*(B^(D.N-1)*D.S.W t) := by rw [mul_pow]; ring
    _ ≤ B*(B^(D.N-1)*D.S.W t) :=
      mul_le_mul_of_nonneg_right hB (mul_nonneg (pow_nonneg g.hA0.le _) g.hW.le)
    _ = _ := by rw [← mul_assoc,← pow_succ', Nat.sub_add_cancel (by have := D.gap; omega)]

lemma child (hv : WideVisit D T A o p) (ha : p.On o a) (hb : p.On o b)
    (h : D.J*elapsed a b = T) (g : Frame D j X (elapsed a b) B)
    (hA : A ≤ 2*B) (h4 : A^4 ≤ 2*B^4) (hB : 2^(D.N-1)*D.J ≤ B)
    (sm : SlowEnough D (elapsed a b) B) (far : 2+40*D.F.C*D.J ≤ B)
    (fit : Fits (p.restrict a b) (elapsed a b) (B^D.N*elapsed a b))
    (test : Comparison X D.v s (p.restrict a b)) (slack : s ≤ B^3*D.S.B (elapsed a b)) :
    Step D j X o (elapsed a b) B (p.restrict a b) := by
  have hab := (earlier (a:=a) (b:=b) (sub_pos.mp g.ht0)).le
  have hp := cut_valid f.cut f.valid ha hb hab
  have bx := cut_box f.cut f.valid ha hb (f.transfer hv g h hA hB)
  have pace := f.paced_sub ha hb h g.ht h4
  exact ⟨g,sm,far,hp,fit,bx,rfl,g.efficient sm hp fit bx rfl pace test slack,pace⟩

end Step

end TetrominoDeposition.Shells.Variables
