/-
Le Chen. Enlargement of the comparison window and elimination of the unknown maximum. Book,
Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Variables.BoxRange

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells.Variables

open Cell (AxisZ)
variable {D : Setup} {X : AxisZ} {o : ZeroOption} {p : History}
  {j : ℕ} {T A B R M h u c : ℝ} {a b d : Layer} {i x y : ℤ}

lemma BaseVisit.raise (hv : BaseVisit D T A o p)
    (ht : 0 < T) (ha : 0 ≤ A) (h : A ≤ B) : BaseVisit D T B o p := by
  obtain ⟨a,ha',hv⟩ := hv
  exact ⟨a,ha',le_trans hv (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha h _)
    (D.phys.W_pos ht).le)⟩

namespace Frame
variable (f : Frame D j X T A)
include f

lemma time_raise (t : Fits p T (A^D.N*T)) (h : A ≤ B) : Fits p T (B^D.N*T) :=
  fits_mono t (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ f.hA0.le h _) f.ht0.le)

lemma enclose {y : ℝ} (hy : A^D.N*D.S.W T < y) :
    ∃ B : ℝ, A ≤ B ∧ y = B^D.N*D.S.W T := by
  have hw := f.hW
  have hn : D.N ≠ 0 := by have := D.gap; omega
  have h : A^D.N < y/D.S.W T := (lt_div_iff₀ hw).mpr hy
  have hp := (zero_lt_one.trans_le (f.A_one _)).trans h
  let B := (y/D.S.W T)^((D.N:ℝ)⁻¹)
  have he : B^D.N = y/D.S.W T := Real.rpow_inv_natCast_pow hp.le hn
  refine ⟨B,?_,by rw [he,div_mul_cancel₀ _ hw.ne']⟩
  exact le_of_not_gt fun h' => h.not_ge (he.ge.trans
    (pow_le_pow_left₀ (Real.rpow_nonneg hp.le _) h'.le D.N))

lemma remove_box (hp : p.Valid X o) (t : Fits p T (A^D.N*T))
    (hv : BaseVisit D T A o p)
    (h : ∀ B : ℝ, A ≤ B → Framed D T B o p → Limited D T B p) :
    StrongBox D T A o p := by
  suffices hb : Framed D T A o p from f.strong hp t hb (h _ le_rfl hb) hv
  obtain ⟨a,ha,hmax⟩ := farthest hp
  rcases le_or_gt |(p.site a:ℝ)| (A^D.N*D.S.W T) with hsmall|hlarge
  · exact hmax.mono hsmall
  obtain ⟨B,hb,he⟩ := f.enclose hlarge
  have hm : Framed D T B o p := hmax.mono he.le
  have hb' := f.hA8.trans hb
  have hn := pow_lt_pow_right₀ (by linarith : 1 < B)
    (show D.k+1 < D.N from D.gap)
  have strong := (f.lift hb).strong hp (f.time_raise t hb) hm (h B hb hm)
    (BaseVisit.raise hv f.ht0 f.hA0.le hb)
  have h1 : |(p.site a:ℝ)| ≤ B^(D.k+1)*D.S.W T := strong _ ha
  exact ((mul_lt_mul_of_pos_right hn f.hW).not_ge (he.ge.trans h1)).elim

lemma bound (hp : p.Valid X o) (t : Fits p T (A^D.N*T))
    (hv : BaseVisit D T A o p) (pr : Limited D T A p) :
    StrongBox D T A o p := by
  apply f.remove_box hp t hv
  intro B hb _
  exact le_trans pr (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ f.hA0.le hb _) f.hB.le)

end Frame

end TetrominoDeposition.Shells.Variables
