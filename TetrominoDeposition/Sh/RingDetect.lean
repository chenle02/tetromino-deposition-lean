/-
Le Chen. T:sh-order: if the selected paths of 0 and y start at one site,
every large box contains the first common ring, at a distance from 0 bounded by the depth of
the backward search. Book, Chapter 20.
-/
module
public import TetrominoDeposition.Sh.RingSlice
public import TetrominoDeposition.Sh.MoveHinge
public import TetrominoDeposition.Sh.AnchorMeeting.Selection
public import TetrominoDeposition.Cell.TurnBudget

@[expose] public section
noncomputable section
set_option autoImplicit false

open Function Set Filter

namespace TetrominoDeposition.Sh.RingTurn

open Graphical Cell MoveSearch
open Cell.Competition (Value Board Letter evaluates shared sharedAt start source keepOrdinary
  supplied schedule letters readsOn)

variable {n : Counts} {t : Time} {y z x : ℤ} {v c : ℝ} {A B W : List Letter} {h : Profile ℝ}

/-! ### A bonus at one input -/

def bonus (h : Profile ℝ) (x : ℤ) : Profile ℝ := fun j => if j = x then h j + 1 else h j

/-- A site whose bonus raises the maximum by one carries a maximizer. -/
lemma bonus_site (h₁ : W.foldr (readRow 1) h z = c)
    (h₂ : W.foldr (readRow 1) (bonus h x) z = c + 1) :
    search 1 z 0 W x + (h x : Value) = (c : Value) := by
  have g := evaluate_search 1 W z 0 h
  have f := evaluate_search 1 W z 0 (bonus h x)
  rw [h₁,zero_add] at g
  rw [h₂,zero_add] at f
  obtain ⟨j,hj⟩ := f.1
  have hj : search 1 z 0 W j + (bonus h x j : Value) = ((c+1:ℝ) : Value) := hj
  have hg : search 1 z 0 W j + (h j : Value) ≤ (c : Value) := g.2 ⟨j,rfl⟩
  by_cases e : j = x
  · subst j
    cases hs : search 1 z 0 W x using WithBot.recBotCoe with
    | bot => rw [hs] at hj; exact absurd hj WithBot.bot_ne_coe
    | coe s =>
      rw [hs] at hj
      simp only [bonus,ite_true] at hj
      have k : s + (h x + 1) = c + 1 := by exact_mod_cast hj
      exact_mod_cast (by linarith : s + h x = c)
  · simp only [bonus,ite_eq_right e] at hj
    rw [hj] at hg
    exact absurd (WithBot.coe_le_coe.mp hg) (by linarith)

lemma joined_at (h₀ : W.foldr (readRow 1) (bonus (tiltLine v) x) 0 =
      W.foldr (readRow 1) (tiltLine v) 0 + 1)
    (h₁ : W.foldr (readRow 1) (bonus (tiltLine v) x) y =
      W.foldr (readRow 1) (tiltLine v) y + 1) : joined y v W [] := by
  unfold joined
  rw [pair_entries]
  exact ⟨x,bonus_site rfl h₀,bonus_site rfl h₁⟩

/-! ### The place of the ring -/

lemma search_nonneg (A : List Letter) (j : ℤ) :
    search 1 0 0 A j = ⊥ ∨ (0 : Value) ≤ search 1 0 0 A j := by
  induction A using List.reverseRecOn generalizing j with
  | nil =>
    by_cases hj : j = 0
    · exact .inr (by simp [search,source,hj])
    · exact .inl (by simp [search,source,hj])
  | append_singleton A z ih =>
    have hs : search 1 0 0 (A ++ [z]) = spread 1 (search 1 0 0 A) z.1 z.2 := by
      rw [search,List.foldl_append]
      rfl
    have up (q : Value) (g : q = ⊥ ∨ 0 ≤ q) : q + ((1:ℝ):Value) = ⊥ ∨ 0 ≤ q + ((1:ℝ):Value) := by
      rcases g with rfl|g
      · exact .inl rfl
      · exact .inr (add_nonneg g (by exact_mod_cast zero_le_one (α := ℝ)))
    rw [hs]
    by_cases hi : j = z.1
    · subst j
      rw [at_launch]
      exact up _ (ih _)
    by_cases hc : z.2 = true ∧ (j = z.1-1 ∨ j = z.1+1)
    · rw [hc.1,at_neighbor 1 _ hc.2]
      rcases max_choice (search 1 0 0 A j) (search 1 0 0 A z.1 + ((1:ℝ):Value)) with h|h <;> rw [h]
      · exact ih j
      · exact up _ (ih _)
    · rw [at_other 1 _ hi (by grind)]
      exact ih j

def distance : Profile ℝ := fun j => |(j:ℝ)|

lemma joins.near {z : Letter} (g : joins y v A z B) :
    |(z.1:ℝ)| ≤ (A ++ z::B).foldr (readRow 1) distance 0 + 1 := by
  rcases z with ⟨i,e⟩
  obtain ⟨hl,hr,hn,j,hj⟩ := g.states 0
  obtain ⟨-,hc,-⟩ := first_shared hl hr hn hj
  have hq := hj.1
  rw [← pair_last (z := (i,e)),pair_entries] at hq
  change search 1 0 0 (A ++ [(i,e)]) j + _ = _ at hq
  have h₀ : (0:Value) ≤ search 1 0 0 (A ++ [(i,e)]) j := by
    rcases search_nonneg (A ++ [(i,e)]) j with k|k
    · rw [k] at hq
      exact absurd hq WithBot.bot_ne_coe
    · exact k
  have g₁ := (evaluate_search 1 (A ++ [(i,e)]) 0 0 (B.foldr (readRow 1) distance)).2 ⟨j,rfl⟩
  rw [zero_add,← List.foldr_append,List.append_assoc,List.singleton_append] at g₁
  have g₂ : distance j ≤ B.foldr (readRow 1) distance j :=
    subword_row 1 (List.nil_sublist B) distance j
  have g₃ := (add_le_add h₀ (WithBot.coe_le_coe.mpr g₂)).trans g₁
  rw [zero_add] at g₃
  have g₄ : |(j:ℝ)| ≤ _ := WithBot.coe_le_coe.mp g₃
  have g₅ : |(i:ℝ)| ≤ |(j:ℝ)| + 1 := by
    rcases hc with rfl|rfl <;> push_cast <;> rw [← sub_le_iff_le_add]
    · linarith [abs_sub_abs_le_abs_sub (i:ℝ) (i-1), show |(i:ℝ)-(i-1)| = 1 by norm_num]
    · linarith [abs_sub_abs_le_abs_sub (i:ℝ) (i+1), show |(i:ℝ)-(i+1)| = 1 by norm_num]
  linarith

/-! ### Large boxes -/

lemma read_le (hn : good n) {i j : ℤ} (g : readsOn i j n full t W) (h : Profile ℝ) (z : ℤ) :
    W.foldr (readRow 1) h z ≤ run 1 n full 0 h t z := by
  obtain ⟨J,hJ,rfl⟩ := g
  obtain ⟨Γ,hΓ,he⟩ := ((eventually_ge_atTop (Finset.Ico i j)).and
    (eventually_run 1 hn (s := 0) (t := t) bot_le z)).exists
  obtain ⟨K,hK,-⟩ := Competition.schedule_exists hn.1 0 t Γ
  rw [he full _,← schedule_run one_mem hK hn]
  exact subword_row 1 (hJ.subword hK hΓ full) _ z

def boxLetters (q : ℕ) (n : Counts) (t : Time) : List Letter :=
  keepOrdinary (supplied (-q : ℤ) (2*q+2) n full t)

lemma box_reads (hn : good n) (q : ℕ) (t : Time) :
    readsOn (-q : ℤ) (-q + ((2*q+2 : ℕ) : ℤ) - 1) n full t (boxLetters q n t) :=
  ((pairedWords.{0} (-q : ℤ) (2*q+2) t).1 n hn.1 full).2

lemma box_run (hn : good n) (t : Time) (z : ℤ) :
    ∀ᶠ q : ℕ in atTop, ∀ h : Profile ℝ,
      (boxLetters q n t).foldr (readRow 1) h z = run 1 n full 0 h t z := by
  obtain ⟨Λ,hΛ⟩ := eventually_atTop.1 (eventually_run 1 hn (s := 0) (t := t) bot_le z)
  filter_upwards [Competition.contains_eventually Λ] with q hq h
  obtain ⟨K,hK,e⟩ := box_reads hn q t
  rw [← e,hΛ _ hq full h,schedule_run one_mem hK hn]

/-! ### The selected input carries both maxima -/

lemma start_line (hn : good n) (v : ℝ) : xi 1 n 0 v = tiltLine v :=
  flow_init (reads_step 1) hn.1 (marks full) (tiltLine v) le_rfl

lemma bonus_run (hn : good n) (v : ℝ) (t : Time) (y : ℤ) :
    run 1 n full 0 (bonus (tiltLine v) (anchorAncestor v 0 t n y)) t y =
      run 1 n full 0 (tiltLine v) t y + 1 := by
  set x := anchorAncestor v 0 t n y with hx
  have hw : Ioo (0:Time) t ⊆ Ioc 0 t := Ioo_subset_Ioc_self
  have hm := (Meeting.optimal_on hn v (r := 0) (t := t) le_rfl hw (Subset.refl _) y).1
  have hv := Meeting.closed_value hn v (r := 0) (T := t) bot_le y
  rw [start_line hn] at hv
  have hv : run 1 n full 0 (tiltLine v) t y = _ := hv
  apply le_antisymm
  · obtain ⟨j,q,cs,hq,e⟩ := (run_max (ρ := 1) (b := full) (s := 0) (t := t) (y := y) hn
      (bonus (tiltLine v) x)).1
    have k := (run_max (ρ := 1) (b := full) (s := 0) (t := t) (y := y) hn (tiltLine v)).2
      ⟨j,q,cs,hq,rfl⟩
    rw [e]
    have : bonus (tiltLine v) x j ≤ tiltLine v j + 1 := by
      unfold bonus
      split <;> linarith
    linarith
  · have k := (run_max (ρ := 1) (b := full) (s := 0) (t := t) (y := y) hn
      (bonus (tiltLine v) x)).2 ⟨_,_,_,hm,rfl⟩
    have e : bonus (tiltLine v) x x = tiltLine v x + 1 := by simp [bonus]
    change bonus (tiltLine v) x x + _ ≤ _ at k
    rw [e] at k
    rw [hv]
    linarith

lemma depth_budget (hn : good n) (hd : exactDepth n) (t : Time) :
    run 1 n full 0 distance t 0 ≤ 2 * (cellSearch n 0 t 0 : ℝ) := by
  obtain ⟨x,_,cs,⟨⟨q,hq⟩,rfl⟩,e⟩ := (run_max (ρ := 1) (b := full) (s := 0) (t := t) (y := 0) hn
    distance).1
  have hp : (cs,x,q) ∈ routes n (marks full) 0 t 0 := hq
  have hl : cs.length ≤ cellSearch n 0 t 0 := short_route hd bot_le hp
  have hw := (cell_size hp).1
  rw [sub_zero] at hw
  have h₁ : |x| ≤ (cellSearch n 0 t 0:ℤ) := hw.trans (Int.ofNat_le.mpr hl)
  rw [e,Meeting.reward_one,two_mul]
  exact add_le_add (by unfold distance; exact_mod_cast h₁) (by exact_mod_cast hl)

/-- On a good list, a common selected input puts the first common ring in every large box. -/
theorem detected (hn : good n) (hd : exactDepth n) (hy : 1 ≤ y) (v : ℝ) (t : Time) {r : ℕ}
    (hr : 2 * cellSearch n 0 t 0 + 1 ≤ r)
    (he : anchorAncestor v 0 t n 0 = anchorAncestor v 0 t n y) :
    ∀ᶠ q : ℕ in atTop, nearJoin y v r (boxLetters q n t) := by
  filter_upwards [box_run hn t 0,box_run hn t y] with q h₀ h₁
  have hj : joined y v (boxLetters q n t) [] := by
    apply joined_at (x := anchorAncestor v 0 t n 0)
    · rw [h₀,h₀,bonus_run hn]
    · rw [h₁,h₁,he,bonus_run hn]
  obtain ⟨A,z,D,hW,hg⟩ := first_join hy hj
  rw [List.append_nil] at hg
  refine ⟨A,z,D,hW,hg,?_⟩
  have k := hg.near
  rw [← hW] at k
  have k₂ := k.trans (add_le_add ((read_le hn (box_reads hn q t) distance 0).trans
    (depth_budget hn hd t)) le_rfl)
  have k₃ : (2 * (cellSearch n 0 t 0:ℝ) + 1) ≤ r := by exact_mod_cast hr
  exact_mod_cast k₂.trans k₃

lemma window_read (hn : good n) (y : ℤ) (v b : ℝ) (t : Time)
    (hw : let x := score 1 n full 0 (initialWindow t) .output v
      let r := score 1 n full y (initialWindow t) .output v + b
      x < r ∧ r < x + 1/2) :
    ∀ᶠ q : ℕ in atTop, priceWindow y v b (boxLetters q n t) := by
  filter_upwards [box_run hn t 0,box_run hn t y] with q h₀ h₁
  have e₀ := run_score hn t v 0
  have e₁ := run_score hn t v y
  dsimp only [priceWindow]
  rw [h₀,h₁]
  change run 1 n full 0 (fun x => v * x) t 0 < run 1 n full 0 (fun x => v * x) t y - v*y + b ∧
    run 1 n full 0 (fun x => v * x) t y - v*y + b < run 1 n full 0 (fun x => v * x) t 0 + 1/2
  rw [e₀,e₁]
  push_cast
  constructor <;> linarith [hw.1,hw.2]

end TetrominoDeposition.Sh.RingTurn
