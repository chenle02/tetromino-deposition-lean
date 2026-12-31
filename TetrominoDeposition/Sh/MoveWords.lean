/-
Le Chen. T:sh-order: a finite backward search with a move reward reads
the forward evolution. Book, Chapter 20. The proof follows the one-cell modules of
`Cell.wordDuality`.
-/
module
public import TetrominoDeposition.Sh.MoveCut
public import TetrominoDeposition.Sh.PathProof
public import TetrominoDeposition.Cell.WordDualityClosure

@[expose] public section
noncomputable section
set_option autoImplicit false

open Set Function Filter

namespace TetrominoDeposition.Sh.MoveSearch

open Graphical Cell Cell.Competition

variable {ρ v : ℝ} {Z : Board} {h : Profile ℝ} {n : Counts} {Λ : Finset ℤ} {s t : Time}
  {J : List Key} {w : Set Time}

/-! ### The search and the terminal reward -/

lemma row_other (ρ : ℝ) (h : Profile ℝ) {i j : ℤ} (e : Bool) (hj : j ≠ i) :
    readRow ρ (i,e) h j = h j := ite_eq_right hj

lemma row_stay (ρ : ℝ) (h : Profile ℝ) (i : ℤ) (e : Bool) : h i + 1 ≤ readRow ρ (i,e) h i := by
  cases e <;> simp [readRow]

lemma row_move (ρ : ℝ) (h : Profile ℝ) {i j : ℤ} (hj : j = i-1 ∨ j = i+1) :
    h j + ρ ≤ readRow ρ (i,true) h i := by
  rcases hj with rfl|rfl <;> simp [readRow]

/-- Moving a finite reward from the board to the profile. -/
lemma value_shift (a : Value) (r x : ℝ) :
    a + (r : Value) + (x : Value) = a + ((x + r : ℝ) : Value) := by
  rw [add_assoc, ← WithBot.coe_add, add_comm r x]

lemma evaluate_spread (i : ℤ) (e : Bool) (g : evaluates Z (readRow ρ (i,e) h) v) :
    evaluates (spread ρ Z i e) h v := by
  have up (j : ℤ) : Z j + (readRow ρ (i,e) h j : Value) ≤ (v : Value) := g.2 (mem_range_self j)
  have hu (j : ℤ) : spread ρ Z i e j + (h j : Value) ≤ (v : Value) := by
    by_cases hj : j = i
    · subst j
      rw [at_launch]
      refine le_trans (le_of_eq (value_shift (Z i) 1 (h i))) (le_trans ?_ (up i))
      exact add_le_add le_rfl (WithBot.coe_le_coe.mpr (row_stay ρ h i e))
    have uj := up j
    rw [row_other ρ h e hj] at uj
    by_cases hn : e = true ∧ (j = i-1 ∨ j = i+1)
    · obtain ⟨rfl,hn⟩ := hn
      rw [at_neighbor _ _ hn, ← max_add_add_right, value_shift]
      exact max_le uj (le_trans (add_le_add le_rfl (WithBot.coe_le_coe.mpr (row_move ρ h hn)))
        (up i))
    · rwa [at_other _ _ hj (by grind)]
  suffices ∃ j, (v : Value) ≤ spread ρ Z i e j + (h j : Value) by
    obtain ⟨j,hj⟩ := this
    exact ⟨⟨j,le_antisymm (hu j) hj⟩,by rintro _ ⟨l,rfl⟩; exact hu l⟩
  obtain ⟨j,hj⟩ := g.1
  simp only at hj
  rw [← hj]
  by_cases he : j = i
  swap
  · rw [row_other ρ h e he]
    exact ⟨j,add_le_add (spread_floor _ _ _ _ _) le_rfl⟩
  subst j
  have stay : Z i + ((h i + 1 : ℝ) : Value) ≤ spread ρ Z i e i + (h i : Value) := by
    rw [at_launch]; exact (value_shift (Z i) 1 (h i)).ge
  cases e with
  | false => exact ⟨i,by simpa [readRow] using stay⟩
  | true =>
    have move (k : ℤ) (hk : k = i-1 ∨ k = i+1) :
        Z i + ((h k + ρ : ℝ) : Value) ≤ spread ρ Z i true k + (h k : Value) := by
      rw [at_neighbor _ _ hk, ← value_shift]
      exact add_le_add (le_max_right _ _) le_rfl
    have hm : readRow ρ (i,true) h i = max (h i+1) (max (h (i-1) + ρ) (h (i+1) + ρ)) := by
      simp [readRow]
    rw [hm]
    rcases max_choice (h i+1) (max (h (i-1) + ρ) (h (i+1) + ρ)) with hc|hc
    · rw [hc]; exact ⟨i,stay⟩
    rw [hc]
    rcases max_choice (h (i-1) + ρ) (h (i+1) + ρ) with ht|ht
    · rw [ht]; exact ⟨i-1,move _ (.inl rfl)⟩
    · rw [ht]; exact ⟨i+1,move _ (.inr rfl)⟩

lemma evaluate_fold (l : List Letter) (Z : Board) (h : Profile ℝ)
    (g : evaluates Z (l.foldr (readRow ρ) h) v) :
    evaluates (l.foldl (fun Y z => spread ρ Y z.1 z.2) Z) h v := by
  induction l generalizing Z with
  | nil => exact g
  | cons z l ih => exact ih _ (evaluate_spread z.1 z.2 g)

lemma evaluate_search (ρ : ℝ) (l : List Letter) (y : ℤ) (a : ℝ) (h : Profile ℝ) :
    evaluates (search ρ y a l) h (a + l.foldr (readRow ρ) h y) :=
  evaluate_fold _ _ _ (evaluate_source _ _ _)

/-! ### The clocks -/

lemma step_at_launch (hρ : ρ ∈ Icc (0 : ℝ) 1) (h : Profile ℝ) (i : ℤ) (e : Bool) :
    step ρ (cell e) 0 (fun c => h (i+c)) = readRow ρ (i,e) h i := by
  rw [(wordLaw ρ hρ).1 e]
  simp [readRow, sub_eq_add_neg]

lemma window_answer (hρ : ρ ∈ Icc (0 : ℝ) 1) (g : ListsWindow n Λ s t w J) (hn : regular n)
    (B : Bits) (h : Profile ℝ) (i : ℤ) :
    Answer (step ρ) (columns n Λ) (marks B) s h i w
      ((letters B J).foldr (readRow ρ) h i) := by
  induction J generalizing w i with
  | nil =>
    apply Answer.leaf
    intro u hu hc
    exact List.not_mem_nil (g.full _ _ hu (cover_iff.mp hc))
  | cons z J ih =>
    have ht := ih (g.tail hn)
    let v := (letters B J).foldr (readRow ρ) h
    change Answer _ _ _ _ _ _ _ (readRow ρ (z.1,B z) v i)
    by_cases he : i = z.1
    · subst i
      have ha := Answer.node (F := step ρ) (s := s) (h := h)
        (g.last hn B) (fun c => v (z.1+c)) (fun c _ => ht (z.1+c))
      rw [sub_self,step_at_launch hρ] at ha
      exact ha
    · rw [show readRow ρ (z.1,B z) v i = v i from ite_eq_right he]
      exact (ht i).window (fun _ => g.same hn he)

lemma schedule_run (hρ : ρ ∈ Icc (0 : ℝ) 1) (g : schedule n Λ s t J) (hn : good n) (B : Bits)
    (h : Profile ℝ) : (letters B J).foldr (readRow ρ) h = run ρ (columns n Λ) B s h t := by
  funext i
  exact ((window_answer hρ (g.window hn.1) hn.1 B h i).flow_eq (reads_step ρ)
    (columns_good hn _).1).symm

lemma eventually_run (ρ : ℝ) (hn : good n) (hst : s ≤ t) (y : ℤ) :
    ∀ᶠ Λ : Finset ℤ in atTop, ∀ (B : Bits) (h : Profile ℝ),
      run ρ n B s h t y = run ρ (columns n Λ) B s h t y := by
  obtain ⟨k,hk⟩ := hn.2 s t hst y
  let S := Finset.Icc (y-4*((k:ℤ)+1)) (y+4*((k:ℤ)+1))
  filter_upwards [eventually_ge_atTop S] with Λ hΛ B h
  refine local_flow (reads_step ρ) hn (marks B) s t hst y (k+1) hk _ _ _ _
    (columns_good hn Λ) (fun _ _ => rfl) ?_ t ⟨hst,le_rfl⟩
  intro i hi u _ g
  rw [abs_le] at hi
  have hmem : i ∈ S := Finset.mem_Icc.mpr (by omega)
  exact fires_columns n (hΛ hmem) _ _ _

/-! ### Reward zero -/

lemma spread_zero : spread 0 = Cell.Competition.spread := by
  funext Z i e j
  simp [spread, Cell.Competition.spread]

lemma row_zero : readRow 0 = Cell.Competition.readRow := by
  funext z h j
  simp [readRow, Cell.Competition.readRow]

lemma act_zero : act 0 = Cell.Competition.act := by
  funext Y i e
  simp [act, Cell.Competition.act, spread_zero]

lemma cut_zero : nextCut 0 = Cell.Competition.nextCut := by
  funext Z k i e
  simp [nextCut, Cell.Competition.nextCut]

lemma residual_zero : residual 0 = Cell.Competition.residual := by
  funext Z k i e
  simp only [residual, Cell.Competition.residual, WithBot.coe_zero, add_zero]
  split_ifs <;> grind

lemma send_zero : send 0 = Cell.Competition.send := by
  funext p ⟨i,e⟩
  cases i <;> simp [send, Cell.Competition.send, act_zero, cut_zero]

end MoveSearch

open MoveSearch

theorem moveDuality : MoveDuality := by
  refine ⟨evaluate_search,fun ρ hρ n hn s t hst =>
    ⟨fun Λ J g B h => schedule_run hρ g hn B h,fun y => ?_⟩⟩
  filter_upwards [eventually_run ρ hn hst y] with Λ he J g B h a
  rw [he B h, ← schedule_run hρ g hn]
  exact evaluate_search _ _ _ _ _

theorem moveRecovery : MoveRecovery := by
  refine ⟨spread_zero,row_zero,?_,act_zero,cut_zero,residual_zero,send_zero⟩
  funext y a w
  simp [search, Cell.Competition.search, spread_zero]

/-- **L3.** -/
theorem anchorSearches : AnchorSearch := ⟨moveCompetition,moveDuality,moveRecovery⟩

end TetrominoDeposition.Sh
