/-
Le Chen. The gain from an extra entry, telescoped over the launches of a finite word
(L:fixed-hole, the deterministic part), and the bound at the winner. Book, Chapter 15.
-/
module

public import TetrominoDeposition.Cell.GainWord

@[expose] public section
noncomputable section

open Function Set

namespace TetrominoDeposition.Cell

open Graphical

namespace Competition

variable {Z W A B : Board} {h : Profile ℝ} {v x c : ℝ} {k i j : ℤ} {e : Bool}

/-! ### Values of boards -/

lemma evaluates_unique (g : evaluates Z h v) (g' : evaluates Z h x) : v = x :=
  WithBot.coe_injective (g.unique g')

lemma evaluates_le (g : evaluates Z h v) (j : ℤ) : Z j + (h j : Value) ≤ v :=
  g.2 ⟨j, rfl⟩

/-- The value of a board under a terminal reward, when the maximum is attained; zero otherwise
(never used there). -/
def worth (Z : Board) (h : Profile ℝ) : ℝ :=
  open Classical in if g : ∃ v, evaluates Z h v then g.choose else 0

lemma worth_eq (g : evaluates Z h v) : worth Z h = v := by
  have g' : ∃ v, evaluates Z h v := ⟨v, g⟩
  rw [worth, dite_eq_left_of_eq_true (eq_true g')]
  exact evaluates_unique g'.choose_spec g

lemma evaluates_mono (hZW : ∀ j, Z j ≤ W j) (g : evaluates Z h v) (g' : evaluates W h x) :
    v ≤ x := by
  obtain ⟨j, hj⟩ := g.1
  apply WithBot.coe_le_coe.mp
  rw [← hj]
  exact (add_le_add (hZW j) le_rfl).trans (evaluates_le g' j)

lemma image_cover (k j : ℤ) (hj : j ≠ k+1) : ∃ i, imageSite k i = j := by
  by_cases h : j ≤ k
  · exact ⟨j, by simp [imageSite, h]⟩
  · refine ⟨j-1, ?_⟩
    unfold imageSite
    split_ifs <;> omega

/-- Evaluating with a vacancy is evaluating the old board at the images. -/
lemma evaluate_insert (g : evaluates Z (fun j => h (imageSite k j)) v) :
    evaluates (insertValue Z k ⊥) h v := by
  obtain ⟨⟨j, hj⟩, hu⟩ := g
  refine ⟨⟨imageSite k j, ?_⟩, ?_⟩
  · change insertValue Z k ⊥ (imageSite k j) + _ = _
    rw [insert_image]
    exact hj
  · rintro _ ⟨j', rfl⟩
    by_cases hm : j' = k+1
    · subst hm
      simp
    · obtain ⟨i, rfl⟩ := image_cover k j' hm
      change insertValue Z k ⊥ (imageSite k i) + _ ≤ _
      rw [insert_image]
      exact hu ⟨i, rfl⟩

lemma evaluate_max (hA : evaluates A h v) (hB : evaluates B h x) :
    evaluates (fun j => max (A j) (B j)) h (max v x) := by
  have e : (fun i => max (A i) (B i) + ((h i : ℝ) : Value)) =
      fun i => max (A i + (h i : Value)) (B i + (h i : Value)) :=
    funext fun i => (max_add_add_right _ _ _).symm
  change IsGreatest (range fun i => max (A i) (B i) + ((h i : ℝ) : Value)) _
  rw [e]
  exact eval_join hA hB

lemma score_act (Y : Pair) (i : ℤ) (e : Bool) :
    score (act Y i e) = spread (score Y) i e := by
  funext j
  simp only [score, act, spread]
  split_ifs
  · exact max_add_add_right _ _ _
  · exact max_max_max_comm _ _ _ _
  · rfl

lemma insert_source (W : Board) (k : ℤ) (x : ℝ) :
    insertValue W k (x : Value) = fun j => max (insertValue W k ⊥ j) (source (k+1) x j) := by
  funext j
  simp only [insertValue, source]
  split_ifs <;> first | omega | simp

lemma start_insert (y : ℤ) (hy : 1 ≤ y) (a : ℝ) :
    insertValue (score (start y a)) 0 ⊥ = score (start (y+1) a) := by
  funext j
  simp only [insertValue, score, start]
  split_ifs <;> first | omega | simp

/-- Every board of the ordinary race, with a vacancy, has a value. -/
lemma evaluate_state (y : ℤ) (a : ℝ) (K : List Letter) (k : ℤ) (h : Profile ℝ) :
    evaluates (insertValue (score (applyPair (start y a) K)) k ⊥) h
      (max (0 + K.foldr readRow (fun j => h (imageSite k j)) 0)
        (a + K.foldr readRow (fun j => h (imageSite k j)) y)) := by
  rw [pair_entries]
  exact evaluate_insert (evaluate_max (evaluate_search K 0 0 _) (evaluate_search K y a _))

/-! ### Insertion before each launch -/

variable (d : ℤ) (L : ℕ)

/-- The race just before launch m. -/
def raceAt (p : Race) (w : List Launch) (m : ℕ) : Race := (w.take m).foldl (boxSend d L) p

/-- The enlarged letters from launch m on. -/
def restLetters (p : Race) (w : List Launch) (m : ℕ) : List Letter := (moved d L p w).drop m

/-- The terminal reward of the enlarged letters from launch m on. -/
def restReward (p : Race) (w : List Launch) (h0 : Profile ℝ) (m : ℕ) : Profile ℝ :=
  (restLetters d L p w m).foldr readRow h0

/-- G_m: run the ordinary race before launch m, insert the vacancy at its cut, and run the
enlarged letters thereafter (Chapter 15). -/
def inserted (p : Race) (w : List Launch) (h0 : Profile ℝ) (m : ℕ) : ℝ :=
  let r := raceAt d L p w m
  worth (insertValue (score r.original) r.cut ⊥) (restReward d L p w h0 m)

/-- D: the gain of the extra entry at one ordinary launch, with h the reward of the later letters
(Chapter 15). Zero when the residual entry is empty. -/
def holeTerm (Z : Board) (k i : ℤ) (e : Bool) (h : Profile ℝ) : ℝ :=
  WithBot.recBotCoe 0
    (fun x => max (x + h (nextCut Z k i e + 1) -
      worth (insertValue (spread Z i e) (nextCut Z k i e) ⊥) h) 0)
    (residual Z k i e)

lemma moved_length (p : Race) (w : List Launch) : (moved d L p w).length = w.length := by
  induction w generalizing p with
  | nil => rfl
  | cons z w ih => simp [moved, ih]

lemma moved_drop (p : Race) (w : List Launch) (m : ℕ) :
    (moved d L p w).drop m = moved d L (raceAt d L p w m) (w.drop m) := by
  induction w generalizing p m with
  | nil => simp [moved]
  | cons z w ih =>
    cases m with
    | zero => rfl
    | succ m => exact ih (boxSend d L p z) m

lemma raceAt_succ (p : Race) (w : List Launch) (m : ℕ) (hm : m < w.length) :
    raceAt d L p w (m+1) = boxSend d L (raceAt d L p w m) w[m] := by
  rw [raceAt, raceAt, List.take_add_one, List.getElem?_eq_getElem hm, Option.toList_some,
    List.foldl_append]
  rfl

lemma restLetters_succ (p : Race) (w : List Launch) (m : ℕ) (hm : m < w.length) :
    restLetters d L p w m =
      (boxAssign d L (raceAt d L p w m).cut w[m].1, w[m].2) :: restLetters d L p w (m+1) := by
  rw [restLetters, restLetters, moved_drop, moved_drop, List.drop_eq_getElem_cons hm,
    raceAt_succ d L p w m hm]
  rfl

lemma raceAt_original (y : ℤ) (u b : ℝ) (w : List Launch) (m : ℕ) :
    (raceAt d L (runPair y u b) w m).original =
      applyPair (start y (b-u*y)) (keepOrdinary (w.take m)) :=
  original_word d L _ _

lemma evaluate_raceAt (y : ℤ) (u b : ℝ) (w : List Launch) (m : ℕ) (h : Profile ℝ) :
    ∃ v, evaluates (insertValue (score (raceAt d L (runPair y u b) w m).original)
      (raceAt d L (runPair y u b) w m).cut ⊥) h v := by
  rw [raceAt_original]
  exact ⟨_, evaluate_state _ _ _ _ _⟩

/-- The flat terminal reward of `excess`: slope zero. -/
def flat : Profile ℝ := fun _ => 0

lemma flat_eq : (fun j : ℤ => (0:ℝ) * (j:ℝ)) = flat := funext fun j => by simp [flat]

lemma inserted_zero (y : ℤ) (hy : 1 ≤ y) (b : ℝ) (w : List Launch) :
    inserted d L (runPair y 0 b) w flat 0 = priced (y+1) 0 b (moved d L (runPair y 0 b) w) := by
  simp only [inserted, raceAt, List.take_zero, List.foldl_nil, restReward, restLetters,
    List.drop_zero]
  change worth (insertValue (score (start y (b-0*y))) 0 ⊥) _ = _
  rw [start_insert y hy]
  set H := (moved d L (runPair y 0 b) w).foldr readRow flat
  have g := evaluate_max (evaluate_source 0 0 H) (evaluate_source (y+1) (b-0*y) H)
  rw [worth_eq (Z := score (start (y+1) (b-0*y))) (by
    convert g using 2 with j
    simp only [score, start, source]
    split_ifs <;> simp)]
  simp only [priced, H]
  rw [flat_eq]
  congr 1
  · ring
  · push_cast
    ring

lemma inserted_length (y : ℤ) (b : ℝ) (w : List Launch) :
    inserted d L (runPair y 0 b) w flat w.length = priced y 0 b (keepOrdinary w) := by
  simp only [inserted]
  rw [raceAt_original]
  have hr : restReward d L (runPair y 0 b) w flat w.length = flat := by
    simp [restReward, restLetters, List.drop_eq_nil_of_le, moved_length]
  rw [hr, worth_eq (evaluate_state _ _ _ _ _), List.take_length]
  have hf : (fun j => flat (imageSite (raceAt d L (runPair y 0 b) w w.length).cut j)) = flat :=
    funext fun j => rfl
  rw [hf]
  simp only [priced]
  rw [flat_eq]
  congr 1
  · simp
  · ring

/-- L:fixed-hole, telescoped: the gain of a finite word is the sum over its
launches of the change from inserting the vacancy just after, rather than
just before, the launch. -/
theorem gain_telescope (y : ℤ) (hy : 1 ≤ y) (b : ℝ) (w : List Launch) :
    gain y 0 b d L w = ∑ m ∈ Finset.range w.length,
      (inserted d L (runPair y 0 b) w flat m - inserted d L (runPair y 0 b) w flat (m+1)) := by
  rw [Finset.sum_range_sub', inserted_zero d L y hy, inserted_length]
  rfl

/-- At an ordinary launch the step is the gain D of the extra entry. -/
theorem step_some (y : ℤ) (b : ℝ) (w : List Launch) (m : ℕ) (hm : m < w.length) (i : ℤ)
    (hz : w[m].1 = some i) :
    let p := runPair y 0 b
    let r := raceAt d L p w m
    inserted d L p w flat m - inserted d L p w flat (m+1) =
      holeTerm (score r.original) r.cut i w[m].2 (restReward d L p w flat (m+1)) := by
  intro p r
  set h := restReward d L p w flat (m+1)
  set Z := score r.original
  set k := r.cut
  set e := w[m].2
  have hrest : restReward d L p w flat m = readRow (imageSite k i, e) h := by
    simp only [restReward, restLetters_succ d L p w m hm, List.foldr_cons, hz, boxAssign]
    rfl
  have hnext : raceAt d L p w (m+1) = send r (some i, e) := by
    rw [raceAt_succ d L p w m hm]
    change boxSend d L r w[m] = _
    rw [show w[m] = (some i, e) from Prod.ext hz rfl]
    rfl
  -- the board after insertion before the launch
  obtain ⟨v, hv⟩ : ∃ v, evaluates (insertValue Z k ⊥) (readRow (imageSite k i, e) h) v :=
    evaluate_raceAt d L y 0 b w m _
  have hG : inserted d L p w flat m = v := by
    simp only [inserted]
    rw [hrest]
    exact worth_eq hv
  have hs := evaluate_spread (imageSite k i) e hv
  rw [vacancy] at hs
  -- the board after insertion after the launch
  obtain ⟨v', hv'⟩ := evaluate_raceAt d L y 0 b w (m+1) h
  have hT : insertValue (score (raceAt d L p w (m+1)).original) (raceAt d L p w (m+1)).cut ⊥ =
      insertValue (spread Z i e) (nextCut Z k i e) ⊥ := by
    rw [hnext]
    simp only [send]
    rw [score_act]
  have hG' : inserted d L p w flat (m+1) = v' := worth_eq hv'
  change evaluates (insertValue (score (raceAt d L p w (m+1)).original)
    (raceAt d L p w (m+1)).cut ⊥) h v' at hv'
  rw [hT] at hv'
  rw [hG, hG', holeTerm]
  rcases hq : residual Z k i e with _ | x
  · change _ = (0:ℝ)
    rw [hq] at hs
    rw [evaluates_unique hs hv', sub_self]
  · change _ = max (x + h (nextCut Z k i e + 1) -
      worth (insertValue (spread Z i e) (nextCut Z k i e) ⊥) h) 0
    rw [worth_eq hv']
    rw [hq, show (some x : Value) = (x : Value) from rfl, insert_source] at hs
    have := evaluates_unique hs (evaluate_max hv' (evaluate_source _ x h))
    rw [this, ← max_sub_sub_right, sub_self, max_comm]

/-- At an extra launch the step is nonnegative, and zero when the vacancy
lies inside the box. -/
theorem step_none (y : ℤ) (b : ℝ) (w : List Launch) (m : ℕ) (hm : m < w.length)
    (hz : w[m].1 = none) :
    let p := runPair y 0 b
    let r := raceAt d L p w m
    0 ≤ inserted d L p w flat m - inserted d L p w flat (m+1) ∧
      (d ≤ r.cut+1 → r.cut+1 < d+L →
        inserted d L p w flat m - inserted d L p w flat (m+1) = 0) := by
  intro p r
  set h := restReward d L p w flat (m+1)
  set T := insertValue (score r.original) r.cut ⊥
  set c := boxAssign d L r.cut none
  set e := w[m].2
  have hrest : restReward d L p w flat m = readRow (c, e) h := by
    simp only [restReward, restLetters_succ d L p w m hm, List.foldr_cons, hz]
    rfl
  have hnext : raceAt d L p w (m+1) = ⟨r.original, act r.enlarged c e, r.cut⟩ := by
    rw [raceAt_succ d L p w m hm]
    change boxSend d L r w[m] = _
    rw [show w[m] = (none, e) from Prod.ext hz rfl]
    rfl
  obtain ⟨v, hv⟩ : ∃ v, evaluates T (readRow (c, e) h) v := evaluate_raceAt d L y 0 b w m _
  obtain ⟨v', hv'⟩ : ∃ v, evaluates T h v := evaluate_raceAt d L y 0 b w m h
  have hG : inserted d L p w flat m = v := by
    simp only [inserted]
    rw [hrest]
    exact worth_eq hv
  have hG' : inserted d L p w flat (m+1) = v' := by
    simp only [inserted]
    rw [hnext]
    exact worth_eq hv'
  have hs := evaluate_spread c e hv
  rw [hG, hG']
  refine ⟨sub_nonneg.mpr (evaluates_mono (fun j => spread_floor _ _ _ _) hv' hs), ?_⟩
  intro h1 h2
  have hc : c = r.cut+1 := by
    simp only [c, boxAssign]
    omega
  change evaluates (spread T c e) h v at hs
  rw [hc, spread_vacant] at hs
  rw [evaluates_unique hs hv', sub_self]

lemma holeTerm_nonneg (Z : Board) (k i : ℤ) (e : Bool) (h : Profile ℝ) :
    0 ≤ holeTerm Z k i e h := by
  unfold holeTerm
  rcases residual Z k i e with _ | x
  · exact le_rfl
  · exact le_max_right _ _

/-- Only an E launch at a boundary site of the cut gains. -/
lemma holeTerm_off (Z : Board) (k i : ℤ) (e : Bool) (h : Profile ℝ)
    (hoff : ¬ (e = true ∧ (i = k ∨ i = k+1))) : holeTerm Z k i e h = 0 := by
  unfold holeTerm
  rw [residual, ite_eq_right_iff.mpr (fun h => absurd h hoff)]
  rfl

/-! ### The bound at the winner (Chapter 15) -/

lemma nextCut_range (Z : Board) (k i : ℤ) (e : Bool) :
    k-1 ≤ nextCut Z k i e ∧ nextCut Z k i e ≤ k+1 := by
  unfold nextCut
  split_ifs <;> omega

/-- If D > 0 then D ≤ 3Y and both boundary totals are within 4Y of the
optimum M. Here i is a site at the optimum and Y − 1 is the largest of the
four bonds of h at i − 1, i, k and k + 1. -/
theorem hole_winner (Z : Board) (k i₀ iw : ℤ) (e : Bool) (h : Profile ℝ) (M : ℝ)
    (hE : ∀ h' : Profile ℝ, ∃ v, evaluates Z h' v)
    (hw : (M : Value) ≤ Z iw + (h iw : Value))
    (hub : ∀ j, Z j + (h j : Value) ≤ M)
    (hpos : 0 < holeTerm Z k i₀ e h) :
    let Y := 1 + max (max |h iw - h (iw-1)| |h (iw+1) - h iw|)
      (max |h (k+1) - h k| |h (k+2) - h (k+1)|)
    holeTerm Z k i₀ e h ≤ 3*Y ∧
      ((M - 4*Y : ℝ) : Value) ≤ Z k + (h k : Value) ∧
      ((M - 4*Y : ℝ) : Value) ≤ Z (k+1) + (h (k+1) : Value) := by
  intro Y
  set k' := nextCut Z k i₀ e
  set T := insertValue (spread Z i₀ e) k' ⊥
  -- the value of the board after the launch and the insertion
  obtain ⟨V, hV⟩ : ∃ V, evaluates T h V := by
    obtain ⟨v, hv⟩ := hE (readRow (i₀, e) (fun j => h (imageSite k' j)))
    exact ⟨v, evaluate_insert (evaluate_spread i₀ e hv)⟩
  -- the residual entry is finite
  unfold holeTerm at hpos ⊢
  rcases hq : residual Z k i₀ e with _ | x
  · rw [hq] at hpos
    exact absurd hpos (lt_irrefl 0)
  rw [hq] at hpos
  change 0 < max (x + h (k'+1) - worth T h) 0 at hpos
  change max (x + h (k'+1) - worth T h) 0 ≤ 3*Y ∧ _
  rw [worth_eq hV] at hpos ⊢
  have hpos' : V < x + h (k'+1) := by
    by_contra hc
    push Not at hc
    rw [max_eq_right (by linarith)] at hpos
    exact lt_irrefl 0 hpos
  have hres : residual Z k i₀ e ≠ ⊥ := by rw [hq]; exact WithBot.coe_ne_bot
  have hon : e = true ∧ (i₀ = k ∨ i₀ = k+1) := by
    by_contra hc
    exact hres (by rw [residual, ite_eq_right_of_eq_false _ _ (eq_false hc)])
  rw [residual, ite_eq_left_of_eq_true _ _ (eq_true hon)] at hq
  -- the two boundary scores are finite and at least x
  have hq' : min (Z k) (Z (k+1)) = (x : Value) := hq
  have hk : (x : Value) ≤ Z k := hq' ▸ min_le_left _ _
  have hk1 : (x : Value) ≤ Z (k+1) := hq' ▸ min_le_right _ _
  obtain ⟨zk, hzk⟩ : ∃ z : ℝ, Z k = z := by
    rcases h' : Z k with _ | z
    · rw [h'] at hk; exact absurd hk (not_le.mpr (WithBot.bot_lt_coe x))
    · exact ⟨z, rfl⟩
  obtain ⟨zk1, hzk1⟩ : ∃ z : ℝ, Z (k+1) = z := by
    rcases h' : Z (k+1) with _ | z
    · rw [h'] at hk1; exact absurd hk1 (not_le.mpr (WithBot.bot_lt_coe x))
    · exact ⟨z, rfl⟩
  rw [hzk] at hk
  rw [hzk1] at hk1
  have hxk : x ≤ zk := WithBot.coe_le_coe.mp hk
  have hxk1 : x ≤ zk1 := WithBot.coe_le_coe.mp hk1
  have hubk : zk + h k ≤ M := by
    have := hub k; rw [hzk] at this; exact WithBot.coe_le_coe.mp (by exact_mod_cast this)
  -- the winner site survives, displaced by at most one
  obtain ⟨zw, hzw⟩ : ∃ z : ℝ, Z iw = z := by
    rcases h' : Z iw with _ | z
    · rw [h'] at hw
      change (M : Value) ≤ ⊥ + ((h iw : ℝ) : Value) at hw
      rw [WithBot.bot_add] at hw
      exact absurd hw (not_le.mpr (WithBot.bot_lt_coe M))
    · exact ⟨z, rfl⟩
  rw [hzw] at hw
  have hwM : M ≤ zw + h iw := WithBot.coe_le_coe.mp (by exact_mod_cast hw)
  have hTw : (zw : Value) ≤ T (imageSite k' iw) := by
    simp only [T, insert_image]
    rw [← hzw]
    exact spread_floor _ _ _ _
  have hTV := (add_le_add hTw (le_refl ((h (imageSite k' iw) : ℝ) : Value))).trans
    (evaluates_le hV (imageSite k' iw))
  have hlow : zw + h (imageSite k' iw) ≤ V := WithBot.coe_le_coe.mp (by exact_mod_cast hTV)
  -- bonds
  have b1 : |h (iw+1) - h iw| ≤ Y - 1 := by
    simp only [Y]; exact (le_max_right _ _).trans (le_max_left _ _) |>.trans (by linarith)
  have b2 : |h (k+1) - h k| ≤ Y - 1 := by
    simp only [Y]; exact (le_max_left _ _).trans (le_max_right _ _) |>.trans (by linarith)
  have b3 : |h (k+2) - h (k+1)| ≤ Y - 1 := by
    simp only [Y]; exact (le_max_right _ _).trans (le_max_right _ _) |>.trans (by linarith)
  have himg : h iw - (Y - 1) ≤ h (imageSite k' iw) := by
    unfold imageSite
    split_ifs
    · linarith [abs_nonneg (h (iw+1) - h iw), b1]
    · linarith [neg_abs_le (h (iw+1) - h iw)]
  have hVM : M - Y + 1 ≤ V := by linarith
  -- the vacancy is k, k+1 or k+2
  obtain ⟨c1, c2⟩ := nextCut_range Z k i₀ e
  have hgk : h (k'+1) ≤ h k + 2*(Y-1) ∧ h (k'+1) ≤ h (k+1) + (Y-1) ∧
      h k ≥ h (k'+1) - 2*(Y-1) ∧ h (k+1) ≥ h (k'+1) - (Y-1) := by
    have a2 := abs_le.mp b2
    have a3 := abs_le.mp b3
    have : k'+1 = k ∨ k'+1 = k+1 ∨ k'+1 = k+2 := by omega
    rcases this with e1|e1|e1 <;> rw [e1] <;> refine ⟨?_, ?_, ?_, ?_⟩ <;>
      linarith [a2.1, a2.2, a3.1, a3.2, abs_nonneg (h (k+1) - h k)]
  have hY : 1 ≤ Y := by linarith [abs_nonneg (h (k+1) - h k)]
  refine ⟨max_le (by linarith [hgk.1]) (by linarith), ?_, ?_⟩
  · rw [hzk, ← WithBot.coe_add]
    exact WithBot.coe_le_coe.mpr (by linarith [hgk.2.2.1])
  · rw [hzk1, ← WithBot.coe_add]
    exact WithBot.coe_le_coe.mpr (by linarith [hgk.2.2.2])

end Competition

end TetrominoDeposition.Cell
