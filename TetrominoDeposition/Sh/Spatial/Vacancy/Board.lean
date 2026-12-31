/- Le Chen. The two choices of which colour to translate. -/
module

public import TetrominoDeposition.Sh.Spatial.Vacancy.Offer

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Classical

namespace TetrominoDeposition.Sh.AnchorMoment.Hole

open Graphical
open Sh.Vacancy (Rows BoundedRows Sorted combined label dest hat launch live last first base
  generator true_iff false_iff)
variable {D : Rows} {b : ℝ} {z i : ℤ}


def board (D : Rows) (b : ℝ) (i : ℤ) : Pair := (D.A i,D.B i + ↑b)

def shifted (D : Rows) (i : ℤ) := (D.H (i-1)).unbotD 0

lemma shift_read (h : BoundedRows D) (i : ℤ) :
    (↑(shifted D i) : Score) = D.H (i-1) := by
  obtain ⟨v,hv⟩ := WithBot.ne_bot_iff_exists.mp (h.cont (i-1))
  rw [shifted,← hv]; rfl

lemma launch_at (F : ℤ → WithBot ℝ) (z i : ℤ) :
    launch z F i = if |i-z| ≤ 1 then max (F i) (F z + 1) else F i := by
  by_cases e : i = z
  · subst i
    have h : F z ≤ F z + 1 := by
      cases F z <;> simp [← WithBot.coe_one,← WithBot.coe_add]
    simp [launch,h]
  simp only [launch,ite_eq_right e,WithBot.coe_one]
  split_ifs <;> first | rfl | (simp only [abs_le] at *; omega)

lemma board_up (D : Rows) (b : ℝ) (z : ℤ) :
    board (Sh.Vacancy.update D z) b = update (board D b) z := by
  funext i
  simp only [board,Sh.Vacancy.update,update,launch_at]
  split
  · rw [← max_add_add_right,add_right_comm (D.B z)]
  rfl

lemma on_board (b : ℝ) (hi : i ∈ live (combined D b)) :
    imageSite (board D b) i - 1 = dest D b i := by
  rcases Sh.Vacancy.labelled hi with e|e
  · simp [imageSite,board,dest,e,(true_iff.mp e).1]
  · simp [imageSite,board,dest,e,(false_iff.mp e).not_ge]

lemma base_le (h : BoundedRows D) (b r : ℝ) :
    base D b ≤ r ↔ ∀ i, charge (board D b) (shifted D) i ≤ ↑r := by
  rw [← WithBot.coe_le_coe,← h.base_eq, Sh.Vacancy.value_le h]
  apply forall_congr'
  intro i
  change _ ↔ combined D b i + ↑(shifted D (imageSite (board D b) i)) ≤ _
  by_cases hi : combined D b i = ⊥
  · simp [hi]
  rw [shift_read h,on_board b hi]

lemma repr (h : BoundedRows D) (b : ℝ) :
    inserted (board D b) (shifted D) = base D b := by
  let S := {v : ℝ | ∃ i, charge (board D b) (shifted D) i = ↑v}
  have bounds (r : ℝ) : r ∈ upperBounds S ↔ base D b ≤ r := by
    rw [base_le h]
    constructor
    · intro e i
      cases eq : charge (board D b) (shifted D) i with
      | none => exact bot_le
      | some v => exact WithBot.coe_le_coe.mpr (e (a := v) ⟨i,eq⟩)
    · rintro e v ⟨i,eq⟩
      exact WithBot.coe_le_coe.mp (eq.ge.trans (e i))
  have hs : S.Nonempty := by
    by_contra! he
    have := (bounds (base D b - 1)).mp (by simp [he])
    linarith
  exact le_antisymm (csSup_le hs ((bounds _).mpr le_rfl))
    ((bounds _).mp (fun _ hv => le_csSup ⟨_,(bounds _).mpr le_rfl⟩ hv))

lemma first_le (h : BoundedRows D) (b r : ℝ) (z : ℤ) :
    first D b z ≤ r ↔ ∀ i, charge (update (board D b) z) (shifted D) i ≤ ↑r := by
  rw [first,base_le (h.up z),board_up]
  rfl

lemma landing (ho : Sorted D b) (hi : i ∈ live (combined D b)) :
    hat D b (dest D b i) = combined D b i := by
  rcases Sh.Vacancy.labelled hi with e|e
  · have h : combined D b (i-1) ≠ ⊥ → label D b (i-1) = some true := by
      intro h
      exact (Sh.Vacancy.labelled (D := D) (b := b) (i := i-1) h).resolve_right
        fun x => by have := ho i (i-1) e x; omega
    by_cases hn : combined D b (i-1) = ⊥
    · simp [hat,dest,Exchange.PriceSample.shiftArr,e,hn]
    · simp [hat,dest,Exchange.PriceSample.shiftArr,e,h hn]
  · have h : label D b (i+1) ≠ some true := fun x => by have := ho _ _ x e; omega
    simp [hat,dest,Exchange.PriceSample.shiftArr,e,h]

lemma last_le (h : BoundedRows D) (ho : Sorted D b) (hz : z ∈ live (combined D b)) (r : ℝ) :
    last D b (dest D b z) ≤ r ↔ base D b ≤ r ∧
      ∀ i, |i-z| ≤ 1 → bill (bump (board D b z)) (shifted D i) (shifted D (i+1)) ≤ ↑r := by
  have shift (i : ℤ) :
      bill (bump (board D b z)) (shifted D i) (shifted D (i+1)) =
        combined D b z + 1 + D.H (i-z+dest D b z) := by
    unfold bill
    rw [joint_bump,shift_read h,shift_read h,← on_board b hz]
    simp only [bump_le,imageSite]
    split <;> congr 2 <;> omega
  let y := dest D b z
  have hs := (Exchange.PriceIdentity.gSup_range_finite D.H
    (Sh.Vacancy.finite_launch (h.shift b) y)).bddAbove
  rw [← WithBot.coe_le_coe,← Sh.Vacancy.last_eq h,Sh.Vacancy.swap h,
    ← WithBot.coe_le_coe (a := base D b),← h.base_eq]
  constructor
  · intro e
    have he (i : ℤ) : launch y (hat D b) i + D.H i ≤ ↑r :=
      (le_csSup hs ⟨i,rfl⟩).trans e
    constructor
    · apply csSup_le (range_nonempty _)
      rintro _ ⟨i,rfl⟩
      exact (add_le_add_left (Sh.Vacancy.launch_ge _ _ i) _).trans (he i)
    · intro i hi
      rw [shift,← landing ho hz]
      refine le_trans ?_ (he (i-z+y))
      rw [launch_at,ite_eq_left (show |i-z+y-y| ≤ 1 by simpa)]
      exact add_le_add_left (le_max_right _ _) _
  · rintro ⟨hbase,hb⟩
    apply csSup_le (range_nonempty _)
    rintro _ ⟨i,rfl⟩
    have he : hat D b i + D.H i ≤ ↑r :=
      (le_csSup (Exchange.PriceIdentity.gSup_range_finite D.H (h.shift b)).bddAbove
        ⟨i,rfl⟩).trans hbase
    change launch y (hat D b) i + D.H i ≤ _
    rw [launch_at]
    split
    next hi =>
      rw [← max_add_add_right]
      refine max_le he ?_
      have hh := hb (i-y+z) (by simpa)
      rw [shift,show i-y+z-z+dest D b z = i by dsimp [y]; omega,← landing ho hz] at hh
      exact hh
    exact he

def debt (p : ℤ → Pair) (f : ℤ → ℝ) (z i : ℤ) :=
  lost (p i) (bump (p z)) (f i) (f (i+1))

def edge (p : ℤ → Pair) (z : ℤ) := left (p z) ∧ (p (z+1)).1 < (p (z+1)).2

lemma account (h : BoundedRows D) (ho : Sorted D b) (hz : z ∈ live (combined D b)) (r : ℝ) :
    last D b (dest D b z) ≤ r ↔ first D b z ≤ r ∧
      ∀ i, |i-z| ≤ 1 → debt (board D b) (shifted D) z i ≤ ↑r := by
  rw [last_le h ho hz,base_le h,first_le h]
  simp only [← forall_and]
  apply forall_congr'
  intro i
  simp only [charge_bill]
  by_cases e : |i-z| ≤ 1
  · simp only [e,forall_true_left,update,ite_true,debt]
    rw [← max_le_iff,competition,max_le_iff]
    rfl
  simp [e,update]

lemma is_left : left (board D b i) ↔ label D b i = some true := by
  rw [Sh.Vacancy.true_iff,and_comm]; rfl

lemma border (ho : Sorted D b) (he : edge (board D b) i) : cut (board D b) = i := by
  apply IsGreatest.csSup_eq
  refine ⟨he.1,?_⟩
  intro j hj
  have := ho j (i+1) (is_left.mp hj) (false_iff.mpr he.2)
  omega

lemma debt_edge (ho : Sorted D b) (hi : |i-z| ≤ 1)
    (hd : debt (board D b) (shifted D) z i ≠ ⊥) :
    (edge (board D b) z ∧ i = z+1) ∨ (edge (board D b) i ∧ z = i+1) := by
  let p := board D b
  change debt p _ z i ≠ ⊥ at hd
  simp only [debt,lost,bump_le] at hd
  rw [abs_le] at hi
  rcases le_or_gt (p i).2 (p i).1 with h₁|h₁ <;>
    rcases le_or_gt (p z).2 (p z).1 with h₂|h₂
  · exact (hd (by simp [h₁,h₂])).elim
  · have hL : left (p i) := ⟨fun e => hd (by simp [h₂.not_ge,e]),h₁⟩
    have := ho i z (is_left.mp hL) (false_iff.mpr h₂)
    have e : z = i+1 := by omega
    exact .inr ⟨⟨hL,by rw [← e]; exact h₂⟩,e⟩
  · have hL : left (p z) := ⟨fun e => hd (by simp [h₁.not_ge,bump,e]),h₂⟩
    have := ho z i (is_left.mp hL) (false_iff.mpr h₁)
    have e : i = z+1 := by omega
    exact .inl ⟨⟨hL,by rw [← e]; exact h₁⟩,e⟩
  exact (hd (by simp [h₁.not_ge,h₂.not_ge])).elim

lemma diff_eq (h : BoundedRows D) (ho : Sorted D b) (hz : z ∈ live (combined D b))
    (i : ℤ) (hi : |i-z| ≤ 1) (r : ℝ)
    (hr : debt (board D b) (shifted D) z i = ↑r)
    (uniq : ∀ j, |j-z| ≤ 1 → debt (board D b) (shifted D) z j ≠ ⊥ → j = i) :
    last D b (dest D b z) - first D b z = max (r - inserted (update (board D b) z) (shifted D)) 0 := by
  have eq : last D b (dest D b z) = max (first D b z) r := by
    apply eq_of_forall_ge_iff
    intro t
    rw [account h ho hz,max_le_iff]
    apply and_congr_right'
    constructor
    · intro e
      exact WithBot.coe_le_coe.mp (hr.ge.trans (e i hi))
    intro e j hj
    by_cases he : debt (board D b) (shifted D) z j = ⊥
    · exact he.le.trans bot_le
    rw [uniq j hj he,hr]
    exact WithBot.coe_le_coe.mpr e
  have hf := repr (h.up z) b
  rw [board_up] at hf
  change inserted (update (board D b) z) (shifted D) = first D b z at hf
  rw [eq,max_comm,← max_sub_sub_right,sub_self,hf]

lemma debts {p : ℤ → Pair} (he : edge p z) (f : ℤ → ℝ) :
    let u := (joint (p z)).unbotD 0
    let v := (joint (p (z+1))).unbotD 0
    debt p f z (z+1) = ↑(min (u+1) v + f (if v ≤ u+1 then z+2 else z+1)) ∧
    debt p f (z+1) z = ↑(min u (v+1) + f (if u < v+1 then z else z+1)) := by
  obtain ⟨u,hu⟩ := WithBot.ne_bot_iff_exists.mp he.1.1
  obtain ⟨v,hv⟩ := WithBot.ne_bot_iff_exists.mp (ne_bot_of_gt (bot_le.trans_lt he.2))
  simp only [debt,lost,bump_le,ite_eq_left he.1.2,ite_eq_right he.2.not_ge,joint,
    max_eq_left he.1.2,max_eq_right he.2.le]
  simp only [bump,← hu,← hv,WithBot.unbotD_coe,← WithBot.coe_one,← WithBot.coe_add,
    WithBot.coe_le_coe,← WithBot.coe_min,show z+1+1=z+2 by omega]
  constructor <;> split_ifs <;> first | rfl | linarith

theorem generator_gain (h : BoundedRows D) (ho : Sorted D b) :
    generator D b = gainAt (board D b) (shifted D) := by
  let k := cut (board D b)
  have key (i j : ℤ) (hi : |j-i| ≤ 1) (hd : debt (board D b) (shifted D) i j ≠ ⊥) :
      edge (board D b) k ∧ ((i = k ∧ j = k+1) ∨ (j = k ∧ i = k+1)) := by
    rcases debt_edge ho hi hd with ⟨e,rfl⟩|⟨e,rfl⟩
    · have eq : k = i := border ho e
      rw [eq]; exact ⟨e,.inl ⟨rfl,rfl⟩⟩
    · have eq : k = j := border ho e
      rw [eq]; exact ⟨e,.inr ⟨rfl,rfl⟩⟩
  have out (i : ℤ) (hi : i ∈ (h.finite b).toFinset)
      (hn : edge (board D b) k → i ≠ k ∧ i ≠ k+1) :
      last D b (dest D b i) - first D b i = 0 := by
    apply sub_eq_zero.mpr
    apply eq_of_forall_ge_iff
    intro r
    rw [account h ho ((h.finite b).mem_toFinset.mp hi)]
    refine and_iff_left ?_
    intro j hj
    by_cases hd : debt (board D b) (shifted D) i j = ⊥
    · exact hd.le.trans bot_le
    obtain ⟨e,e'⟩ := key i j hj hd
    have := hn e
    omega
  rw [Sh.Vacancy.paired_sum h ho]
  unfold gainAt
  dsimp only
  split
  next he =>
    have e : edge (board D b) k := he
    have hl : k ∈ live (combined D b) := ne_bot_of_gt
      ((bot_lt_iff_ne_bot.mpr e.1.1).trans_le (le_max_left _ _))
    have hr : k+1 ∈ live (combined D b) := ne_bot_of_gt
      ((bot_le.trans_lt e.2).trans_le (le_max_right _ _))
    have sub : ({k,k+1} : Finset ℤ) ⊆ (h.finite b).toFinset := by
      intro i hi
      simp at hi
      exact (h.finite b).mem_toFinset.mpr (hi.elim (fun x => x.symm ▸ hl) (fun x => x.symm ▸ hr))
    rw [← Finset.sum_subset sub (fun i hi hn => out i hi (fun _ => by simpa using hn)),
      Finset.sum_insert (by simp),Finset.sum_singleton]
    obtain ⟨L,R⟩ := debts e (shifted D)
    exact congrArg₂ (· + ·)
      (diff_eq h ho hl (k+1) (by simp) _ L (fun j hj hd => by have := (key _ _ hj hd).2; omega))
      (diff_eq h ho hr k (by simp) _ R (fun j hj hd => by have := (key _ _ hj hd).2; omega))
  next he => exact Finset.sum_eq_zero (fun i hi => out i hi (fun e => (he e).elim))

end TetrominoDeposition.Sh.AnchorMoment.Hole
