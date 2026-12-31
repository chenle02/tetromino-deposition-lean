/-
Le Chen. I1. Book, Chapter 20. Adapted for move reward 3/4 from Sh/RingPay.
-/
module
public import TetrominoDeposition.Sh.UprightGrowth.RingJoin
public import TetrominoDeposition.Cell.PriceGainClosure

@[expose] public section
noncomputable section
set_option autoImplicit false

open Function Set

namespace TetrominoDeposition.Sh.Upright.Growth.Turn

open Graphical Cell MoveSearch
open Cell.Competition (Value Board Pair Race Launch Letter shared sharedAt evaluates start
  source Aligned LeftAt RightAt imageSite beginRace runPair keepOrdinary boxAssign account)

variable {Y V : Pair} {Z : Board} {h : Profile ℝ} {i j k y : ℤ} {e : Bool}
  {x r a v b : ℝ} {A B C D : List Letter} {z : Letter} {p : Race} {d : ℤ} {L : ℕ}

/-! ### The quarter lattice -/

def onLattice (Z : Board) (a : ℝ) : Prop :=
  ∀ j, Z j = ⊥ ∨ ∃ n : ℤ, Z j = ((a + n / 4 : ℝ) : Value)

lemma lattice_add {q : Value} (g : q = ⊥ ∨ ∃ n : ℤ, q = ((a + n/4 : ℝ) : Value))
    (k : ℤ) (b : ℝ) (hk : b = k/4) :
    q + (b:Value) = ⊥ ∨ ∃ n : ℤ, q + (b:Value) = ((a + n/4 : ℝ) : Value) := by
  rcases g with rfl|⟨n,rfl⟩
  · exact .inl rfl
  · refine .inr ⟨n+k,?_⟩
    rw [← WithBot.coe_add, hk]
    apply congrArg (fun x : ℝ => (x:Value))
    push_cast
    ring

lemma lattice_ring (g : onLattice Z a) (i : ℤ) (e : Bool) : onLattice (MoveSearch.spread (3/4) Z i e) a := by
  intro j
  by_cases hi : j = i
  · subst j
    rw [at_launch]
    exact lattice_add (g i) 4 1 (by norm_num)
  by_cases hc : e = true ∧ (j = i-1 ∨ j = i+1)
  · obtain ⟨rfl,hc⟩ := hc
    rw [at_neighbor (3/4) _ hc]
    rcases max_choice (Z j) (Z i + ((3/4:ℝ):Value)) with h|h <;> rw [h]
    · exact g j
    · exact lattice_add (g i) 3 (3/4) (by norm_num)
  · rw [at_other (3/4) _ hi (by grind)]
    exact g j

lemma lattice_search (y : ℤ) (a : ℝ) (A : List Letter) : onLattice (search (3/4) y a A) a := by
  induction A using List.reverseRecOn with
  | nil =>
    intro j
    by_cases hj : j = y
    · exact .inr ⟨0,by simp [search,source,hj]⟩
    · exact .inl (by simp [search,source,hj])
  | append_singleton A z ih =>
    rw [search,List.foldl_append]
    exact lattice_ring ih z.1 z.2

lemma gap_exact (gl : onLattice Y.left 0) (gr : onLattice Y.right a)
    (_hx : x < r) (hr : r < x+1/4) (hc : ∃ n : ℤ, r - x = a + n/4) : gapRule Y (r-x) := by
  intro i j l m hl hm hlt
  obtain ⟨n₀,h₀⟩ := hc
  rcases gl i with e|⟨n₁,e₁⟩
  · simp [hl] at e
  rcases gr j with e|⟨n₂,e₂⟩
  · simp [hm] at e
  have c₁ : l = 0 + n₁/4 := by rw [hl] at e₁; exact_mod_cast e₁
  have c₂ : m = a + n₂/4 := by rw [hm] at e₂; exact_mod_cast e₂
  have key : (n₀ + n₁ : ℤ) - 1 < n₂ := by
    have : ((n₀ + n₁ : ℤ):ℝ) - 1 < n₂ := by push_cast; linarith
    exact_mod_cast this
  have key' : ((n₀ + n₁ : ℤ):ℝ) ≤ n₂ := by exact_mod_cast (by omega : n₀ + n₁ ≤ n₂)
  push_cast at key'
  linarith

/-- The first common site itself fixes the class of the price. -/
lemma gap_of_shared (gl : onLattice Y.left 0) (gr : onLattice Y.right a)
    (hx : x < r) (hr : r < x+1/4) (hs : shared (act (3/4) Y i e) h x r) : gapRule Y (r-x) := by
  obtain ⟨j,h₁,h₂⟩ := hs
  obtain ⟨s,hs,e₁⟩ := finite_part h₁
  obtain ⟨m,hm,e₂⟩ := finite_part h₂
  rcases lattice_ring gl i e j with q|⟨n₁,q₁⟩
  · simp [show MoveSearch.spread (3/4) Y.left i e j = _ from hs] at q
  rcases lattice_ring gr i e j with q|⟨n₂,q₂⟩
  · simp [show MoveSearch.spread (3/4) Y.right i e j = _ from hm] at q
  have c₁ : s = 0 + n₁/4 := by rw [show MoveSearch.spread (3/4) Y.left i e j = _ from hs] at q₁; exact_mod_cast q₁
  have c₂ : m = a + n₂/4 := by rw [show MoveSearch.spread (3/4) Y.right i e j = _ from hm] at q₂; exact_mod_cast q₂
  exact gap_exact gl gr hx hr ⟨n₂-n₁,by push_cast; linarith⟩

/-! ### Following the common path one step to the right of the cut -/

/-- The reading of a suffix with a terminal profile. -/
def tailValue (h : Profile ℝ) (w : List Launch) : Profile ℝ :=
  (keepOrdinary w).foldr (readRow (3/4)) h

lemma tail_extra (h : Profile ℝ) (e : Bool) (w : List Launch) :
    tailValue h ((none,e)::w) = tailValue h w := rfl

lemma tail_ring (h : Profile ℝ) (i : ℤ) (e : Bool) (w : List Launch) :
    tailValue h ((some i,e)::w) = readRow (3/4) (i,e) (tailValue h w) := rfl

lemma beyond_cut (ha : Aligned Y V k) (hx : x < r) (hj : sharedAt Y h x r j) : k < j := by
  by_contra hle
  have g := add_le_add (ha.1 j (by omega)).1 (le_refl (h j : Value))
  rw [hj.1,hj.2] at g
  exact absurd (WithBot.coe_le_coe.mp g) (not_le.mpr hx)

lemma carry_shift (h : Profile ℝ) (hx : x < r) (m : ℝ) (w : List Launch) (p : Race) (j : ℤ)
    (ha : Aligned p.original p.enlarged p.cut)
    (hl : evaluates p.original.left (tailValue h w) x)
    (hr : evaluates p.original.right (tailValue h w) r)
    (hj : sharedAt p.original (tailValue h w) x r j)
    (hm : (m : Value) ≤ p.enlarged.left (j+1) + (tailValue h w j : Value)) :
    ∃ l, (m : Value) ≤ (w.foldl (boxSend (3/4) d L) p).enlarged.left (l+1) + (h l : Value) := by
  induction w generalizing p j with
  | nil => exact ⟨j,hm⟩
  | cons z w ih =>
    have ha' := align_box_step (ρ := 3/4) d L ha z
    rcases z with ⟨_|i,e⟩
    · rw [tail_extra] at hl hr hj hm
      exact ih _ j ha' hl hr hj (hm.trans (add_le_add (spread_floor _ _ _ _ _) le_rfl))
    · rw [tail_ring] at hl hr hj hm
      have hc := beyond_cut ha hx hj
      obtain ⟨l,g,he,hw⟩ := ring_walk i j e (tailValue h w)
      refine ih _ l ha' (evaluate_spread i e hl) (evaluate_spread i e hr)
        (step_shared he hw hl hr hj) ?_
      refine hm.trans ?_
      rw [he,← value_shift]
      refine add_le_add (hw p.enlarged.left 1 (imageSite p.cut i) ?_) le_rfl
      rintro rfl
      exact ite_eq_right (by omega)

/-- Rings away from the two sites beside the vacancy change nothing there. -/
lemma quiet_word (R : List Launch) (p : Race)
    (hR : ∀ z ∈ R, z.1 ≠ some p.cut ∧ z.1 ≠ some (p.cut+1)) (h : Profile ℝ) :
    let q := R.foldl (boxSend (3/4) d L) p
    q.cut = p.cut ∧ (∀ j, p.original.left j ≤ q.original.left j) ∧
      (∀ j, p.original.right j ≤ q.original.right j) ∧
      (∀ j, p.enlarged.left j ≤ q.enlarged.left j) ∧
      tailValue h R (p.cut+1) = h (p.cut+1) := by
  induction R generalizing p with
  | nil => exact ⟨rfl,fun _ => le_rfl,fun _ => le_rfl,fun _ => le_rfl,rfl⟩
  | cons z R ih =>
    have hz := hR z (by simp)
    have hc : (boxSend (3/4) d L p z).cut = p.cut := by
      rcases z with ⟨_|i,e⟩
      · rfl
      · change nextCut (3/4) _ p.cut i e = p.cut
        have h₁ : i ≠ p.cut := fun g => hz.1 (by rw [g])
        have h₂ : i ≠ p.cut+1 := fun g => hz.2 (by rw [g])
        simp [nextCut,h₁,h₂]
    obtain ⟨g₁,g₂,g₃,g₄,g₅⟩ := ih (boxSend (3/4) d L p z) (by
      intro u hu
      rw [hc]
      exact hR u (List.mem_cons_of_mem _ hu))
    rw [hc] at g₁ g₅
    refine ⟨g₁,fun j => le_trans ?_ (g₂ j),fun j => le_trans ?_ (g₃ j),
      fun j => le_trans ?_ (g₄ j),?_⟩
    · rcases z with ⟨_|i,e⟩
      · exact le_rfl
      · exact spread_floor _ _ _ _ _
    · rcases z with ⟨_|i,e⟩
      · exact le_rfl
      · exact spread_floor _ _ _ _ _
    · rcases z with ⟨_|i,e⟩ <;> exact spread_floor _ _ _ _ _
    · rcases z with ⟨_|i,e⟩
      · exact g₅
      · rw [tail_ring,row_other (3/4) _ e (fun g => hz.2 (by rw [g])),g₅]

lemma tail_append (h : Profile ℝ) (u w : List Launch) :
    tailValue h (u ++ w) = tailValue (tailValue h w) u := by
  simp [tailValue,keepOrdinary]

lemma evaluate_box (w : List Launch) (p : Race) (h : Profile ℝ)
    (hl : evaluates p.original.left (tailValue h w) x)
    (hr : evaluates p.original.right (tailValue h w) r) :
    let q := w.foldl (boxSend (3/4) d L) p
    evaluates q.original.left h x ∧ evaluates q.original.right h r := by
  intro q
  have e : q.original = applyPair (3/4) p.original (keepOrdinary w) := original_word (3/4) d L p w
  rw [e,pair_projection]
  exact ⟨evaluate_fold _ _ _ hl,evaluate_fold _ _ _ hr⟩

/-- One extra ring at the vacancy is worth at least 3/4. -/
lemma extra_point (hx : x < r) (R T : List Launch) (p : Race) (h : Profile ℝ)
    (ha : Aligned p.original p.enlarged p.cut)
    (hR : ∀ z ∈ R, z.1 ≠ some p.cut ∧ z.1 ≠ some (p.cut+1))
    (hd : d ≤ p.cut+1) (hd' : p.cut+1 ≤ d+L-1)
    (hl : evaluates p.original.left (tailValue h (R ++ (none,true)::T)) x)
    (hr : evaluates p.original.right (tailValue h (R ++ (none,true)::T)) r)
    (hj : sharedAt p.original (tailValue h (R ++ (none,true)::T)) x r (p.cut+1))
    (hm : (x : Value) ≤ p.enlarged.left (p.cut+1) +
      (tailValue h (R ++ (none,true)::T) (p.cut+1) : Value)) :
    ∃ l, ((x+3/4:ℝ) : Value) ≤
      ((R ++ (none,true)::T).foldl (boxSend (3/4) d L) p).enlarged.left (l+1) + (h l : Value) := by
  rw [tail_append,tail_extra] at hl hr hj hm
  obtain ⟨g₁,g₂,g₃,g₄,g₅⟩ := quiet_word (d := d) (L := L) R p hR (tailValue h T)
  obtain ⟨el,er⟩ := evaluate_box (d := d) (L := L) R p (tailValue h T) hl hr
  rw [g₅] at hm
  unfold sharedAt at hj
  rw [g₅] at hj
  rw [List.foldl_append,List.foldl_cons]
  let q := R.foldl (boxSend (3/4) d L) p
  have hq : Aligned q.original q.enlarged q.cut := align_box d L ha R
  have hc : boxAssign d L q.cut none = p.cut+1 := by
    rw [show q.cut = p.cut from g₁]
    change max d (min (p.cut+1) (d+L-1)) = p.cut+1
    omega
  refine carry_shift h hx (x+3/4) T (boxSend (3/4) d L q (none,true)) (p.cut+1)
    (align_box_step d L hq _) el er
    ⟨le_antisymm (el.2 ⟨_,rfl⟩) (hj.1.symm.trans_le (add_le_add (g₂ _) le_rfl)),
      le_antisymm (er.2 ⟨_,rfl⟩) (hj.2.symm.trans_le (add_le_add (g₃ _) le_rfl))⟩ ?_
  change _ ≤ MoveSearch.spread (3/4) q.enlarged.left (boxAssign d L q.cut none) true (p.cut+1+1) + _
  rw [hc,at_neighbor (3/4) _ (Or.inr rfl)]
  have k₁ := add_le_add (hm.trans (add_le_add (g₄ (p.cut+1)) le_rfl)) (le_refl ((3/4:ℝ):Value))
  rw [← WithBot.coe_add,add_right_comm] at k₁
  exact k₁.trans (add_le_add (le_max_right _ _) le_rfl)

end TetrominoDeposition.Sh.Upright.Growth.Turn
