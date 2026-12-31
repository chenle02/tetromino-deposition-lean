/-
Le Chen. I8b. Book, Chapter 20. Identification of all scores at the cut, including
missing paths.
-/
module

public import TetrominoDeposition.Sh.UprightSpatial.Moments.Gains.Peak
public import TetrominoDeposition.Sh.Bar
public import TetrominoDeposition.Bar.PriceBound

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set
open scoped ENNReal Classical

namespace TetrominoDeposition.Sh.UprightSpatial.Moments.Insertion

open Graphical Upright Bar
open BarTest (free)

variable {x : Counts} {s t : Time} {n : ℕ} {a i : ℤ}

def cells (v : WithBot ℝ) : WithBot ℝ := v.map (fun x => 4*x)

@[simp] lemma cells_bot : cells ⊥ = ⊥ := rfl

@[simp] lemma cells_coe (x : ℝ) : cells ↑x = ↑(4*x : ℝ) := rfl

lemma strict : StrictMono cells := by
  intro x y h
  cases x <;> cases y <;> simp_all only [cells_bot,cells_coe,WithBot.coe_lt_coe,WithBot.bot_lt_coe,not_lt_bot]
  linarith

@[simp] lemma cells_eq_bot (v : WithBot ℝ) : cells v = ⊥ ↔ v = ⊥ :=
  strict.injective.eq_iff (b := ⊥)

lemma cells_add (u v : WithBot ℝ) : cells (u+v) = cells u + cells v := by
  cases u <;> cases v <;> simp only [cells_coe,cells_bot,WithBot.bot_add,WithBot.add_bot,← WithBot.coe_add,mul_add]

def offers (n : ℕ) : Ordered.Offers := ⟨1,Nat.one_pos,fun _ => 0,fun _ => 0,n⟩

lemma physical (hx : good x) (hst : s ≤ t) (i j : ℤ) :
    pval x edgeMarks s t i j = cells (best (3/4) x full s t i j) := by
  rw [Upright.scale.kernel (by norm_num) hx hst]
  change (Cell.passage x Upright.M s t i j).map (fun z : ℤ => (z : ℝ)) = _
  cases Cell.passage x Upright.M s t i j <;> simp only [WithBot.map_bot,WithBot.map_coe,cells_bot,cells_coe,WithBot.coe_eq_coe]
  ring

lemma left_arrival (hx : good x) (hst : s ≤ t) (n : ℕ) (a i : ℤ) :
    dA x edgeMarks s t (offers n) i = cells (arrival x t s n a i).1 := by
  simp [dA,offers,arrival,IntegerContacts.priced,IntegerContacts.arrivalScore,physical hx hst]
  exact Finset.sup_const (Finset.univ_nonempty (α := Fin 1)) _

lemma right_arrival (hx : good x) (hst : s ≤ t) (n : ℕ) (a i : ℤ) :
    dJ x edgeMarks s t (offers n) i + ((a:ℝ) : WithBot ℝ) =
      cells (arrival x t s n a i).2 := by
  simp [dJ,offers,arrival,IntegerContacts.priced,IntegerContacts.arrivalScore,
    physical hx hst,cells_add,-WithBot.coe_mul]
  congr 2
  ring

lemma joint_arrival (hx : good x) (hst : s ≤ t) (n : ℕ) (a i : ℤ) :
    fArr x edgeMarks s t (offers n) a i = cells (joint (arrival x t s n a i)) := by
  rw [fArr,left_arrival hx hst n a,right_arrival hx hst,joint,strict.monotone.map_max]

lemma continuation (hx : good x) (s : Time) (i : ℤ) :
    hMax x edgeMarks s i = ↑(4 * free x s i : ℝ) := by
  have hh := IntegerContacts.continuation_cut pathMaxima scoreMaxima hx (show (0:Time) ≤ s from bot_le) i
  have hz (j : ℤ) : IntegerContacts.continuation x 0 j = 0 := by
    rw [IntegerContacts.continuation_eq_run scoreMaxima hx]
    unfold run
    rw [flow_init (reads_step (3/4)) hx.1 _ (0 : Profile ℝ) le_rfl]
    rfl
  have h0 : IntegerContacts.continuation x 0 = 0 := funext hz
  rw [h0] at hh
  simp only [Pi.zero_apply,WithBot.coe_zero,add_zero] at hh
  refine IsGreatest.csSup_eq ?_
  constructor
  · obtain ⟨j,hj⟩ := hh.1
    exact ⟨j,by dsimp only at hj ⊢; rw [physical hx (show (0:Time) ≤ s from bot_le),hj]; rfl⟩
  · rintro _ ⟨j,rfl⟩
    dsimp only
    rw [physical hx (show (0:Time) ≤ s from bot_le)]
    exact strict.monotone (hh.2 (mem_range_self j))

lemma total_cells (hx : good x) (hst : s ≤ t) (n : ℕ) (a i : ℤ) :
    fArr x edgeMarks s t (offers n) a i + hMax x edgeMarks s i =
      cells (total x t s n a i) := by
  rw [total,cells_add,joint_arrival hx hst,continuation hx,cells_coe]

end TetrominoDeposition.Sh.UprightSpatial.Moments.Insertion
