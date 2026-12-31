/-
Le Chen. Actual connections in the small cone. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Variables.InsideCone

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells.Variables

open Cell (AxisZ)
variable {D : Setup} {X : AxisZ} {o : ZeroOption} {p : History}
  {j : ℕ} {T A B R M h u c : ℝ} {a b d : Layer} {i x y : ℤ}

namespace Frame
variable (f : Frame D j X T A)
include f

lemma small_conn (sm : SlowEnough D T A)
    (ha : IsLayer o a) (hb : IsLayer o b) (hl : - (A^D.N*T) ≤ time a)
    (hr : time b ≤ A^D.N*T) (he : elapsed a b = T)
    (hx : nearSite (A^D.N*D.S.W T) x) (hy : nearSite (A^D.N*D.S.W T) y)
    (hz : |(y:ℝ)-x| ≤ A^5*D.S.W T) :
    ∃ q, Endpoints X o a b x y q ∧
      q.cost D.v ≤ (1+D.ε)*D.F.Φ T ((y:ℝ)-x) + A^3*D.S.B T := by
  obtain ⟨h1,h2⟩ := f.cone_poly sm hz
  refine f.act.upper T A f.ht f.la f.c (f.small_error sm) o a b ha hb hl hr he x y hx hy h1 ?_
  have h3 := mul_le_mul_of_nonneg_right
    (f.A_power ((Nat.le_add_right _ 2).trans D.gap)) f.hB.le
  have h4 := mul_nonneg (pow_nonneg f.hA0.le 3) f.hB.le
  linarith only [h2,h3,h4,mul_nonneg D.tol.le (D.shape.nonneg T ((y:ℝ)-x) f.ht0.le)]

lemma affordable (sm : SlowEnough D T A)
    (ha : IsLayer o a) (hb : IsLayer o b) (hl : -(A^D.N*T) ≤ time a)
    (hr : time b ≤ A^D.N*T) (he : elapsed a b = T)
    (hx : nearSite (A^D.N*D.S.W T) x) (hy : nearSite (A^D.N*D.S.W T) y)
    (hz : |(y:ℝ)-x| ≤ A^5*D.S.W T) :
    ∃ q, Endpoints X o a b x y q ∧ Limited D T A q := by
  obtain ⟨q,hq,hp⟩ := f.small_conn sm ha hb hl hr he hx hy hz
  refine ⟨q,hq,le_trans hp ?_⟩
  linarith only [(f.cone_poly sm hz).2,mul_nonneg (pow_nonneg f.hA0.le 3) f.hB.le]

lemma same_site (sm : SlowEnough D T A)
    (ha : IsLayer o a) (hb : IsLayer o b) (hl : -(A^D.N*T) ≤ time a)
    (hr : time b ≤ A^D.N*T) (he : elapsed a b = T)
    (hx : nearSite (A^D.N*D.S.W T) x) :
    ∃ q, Endpoints X o a b x x q ∧ q.cost D.v ≤ A^3*D.S.B T := by
  have hz : |(x:ℝ)-x| ≤ A^5*D.S.W T := by
    rw [sub_self,abs_zero]
    exact mul_nonneg (pow_nonneg f.hA0.le _) f.hW.le
  obtain ⟨q,hq,hp⟩ := f.small_conn sm ha hb hl hr he hx hx hz
  rw [sub_self,D.shape.at_origin f.ht0.le,mul_zero,zero_add] at hp
  exact ⟨q,hq,hp⟩

lemma weak_pace (t : Fits p T (A^D.N*T)) (hp : p.Valid X o)
    (bx : Framed D T A o p) (len : p.duration = T)
    (h : p.cost D.v ≤ 2*(A^3*D.S.B T)) : Paced D T A p := by
  have h1 := f.lower o p hp t.1 t.2.1 t.2.2 bx
  rw [len] at h1
  have h2 := mul_le_of_le_one_right (mul_nonneg (pow_nonneg f.hA0.le 3) f.hB.le)
    (toll_one f.ht1 D.phys.decay_pos le_rfl)
  have h3 := half_price D.shape D.half f.ht0.le ((sub_le_sub_left h2 _).trans h1)
  change D.F.Φ T (displacement p) ≤ _ at h3
  have h4 : D.F.Φ T (displacement p) ≤ 6*A^3*D.S.B T := by linarith only [h3,h]
  apply ((D.linear T f.ht).disp D.phys D.shape f.ht0 f.ht0.le le_rfl h4).trans
  apply mul_le_mul_of_nonneg_right _ f.hW.le
  rw [pow_succ A 3]
  have ht : 1+6*D.F.C ≤ A := by linarith [f.margin,D.C_pos]
  linarith only [f.A_one 3,mul_le_mul_of_nonneg_right ht (pow_nonneg f.hA0.le 3)]

end Frame

end TetrominoDeposition.Shells.Variables
