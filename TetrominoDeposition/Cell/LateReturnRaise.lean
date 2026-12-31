/-
Le Chen. The pairs of an old and a new field for which the best total rises, as a measurable
set of pairs. Book, Chapter 15.
-/
module

public import TetrominoDeposition.Cell.LateReturnWinner

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace TetrominoDeposition.Cell.LateReturn

open Graphical IncrementSupply Competition Redraw

/-- The maximum rises, by at most g, and the rewards farther than d from i do
not change. -/
def Raise (Z : Board) (r r' : Profile ℝ) (i : ℤ) (d : ℕ) (g : ℝ) : Prop :=
  ∃ m m' : ℝ, evaluates Z r m ∧ evaluates Z r' m' ∧ m < m' ∧ m' ≤ m + g ∧
    ∀ j, Z j ≠ ⊥ → (d:ℤ) ≤ |i-j| → r' j = r j

/-- The same for a pair of fields, in all large boxes. -/
def raised (t s : Time) (y a i : ℤ) (d : ℕ) (g : ℝ) : Set (ClockField × ClockField) :=
  {p | ∀ᶠ q : ℕ in atTop, Raise (score (race p.1 t s y a q).original)
    (reward p.1 s q) (reward p.2 s q) i d g}

lemma read_pair {E : Type*} [MeasurableSpace E] (t s : Time) (y a : ℤ) (q : ℕ)
    (F : Race → Profile ℝ → Profile ℝ → E) :
    Measurable fun p : ClockField × ClockField =>
      F (race p.1 t s y a q) (reward p.1 s q) (reward p.2 s q) := by
  let _ : MeasurableSpace (List Launch) := ⊤
  have : MeasurableSingletonClass (List Launch) := ⟨fun _ => trivial⟩
  let f := fun p : (List Launch × List Launch) × List Launch =>
    F (p.1.1.foldl (boxSend (-q : ℤ) (2*q+2)) (runPair y 0 a))
      ((p.1.2.map (restore (-q : ℤ) (2*q+2))).foldr readRow fun _ => 0)
      ((p.2.map (restore (-q : ℤ) (2*q+2))).foldr readRow fun _ => 0)
  have w := fieldWord_meas (-q : ℤ) (2*q+2) s
  exact (measurable_of_countable f).comp
    (((((fieldWord_meas (-q : ℤ) (2*q+2) (t-s)).comp (restart_meas (fun _ => s))).comp
      measurable_fst).prodMk (w.comp measurable_fst)).prodMk (w.comp measurable_snd))

lemma raised_meas (t s : Time) (y a i : ℤ) (d : ℕ) (g : ℝ) :
    MeasurableSet (raised t s y a i d g) := by
  let F := fun (p : Race) (r r' : Profile ℝ) => Raise (score p.original) r r' i d g
  have e : raised t s y a i d g = ⋃ m : ℕ, ⋂ q : ℕ, ⋂ (_ : m ≤ q),
      {p | F (race p.1 t s y a q) (reward p.1 s q) (reward p.2 s q)} := by
    ext f
    simp only [raised, mem_ofPred_eq, eventually_atTop, mem_iUnion, mem_iInter, F]
  rw [e]
  exact MeasurableSet.iUnion fun m => MeasurableSet.iInter fun q =>
    MeasurableSet.iInter fun _ => measurableSet_setOfPred.2 (read_pair t s y a q F)

lemma evaluates_congr {Z : Board} {r r' : Profile ℝ} (he : ∀ j, Z j ≠ ⊥ → r j = r' j) {m : ℝ}
    (h : evaluates Z r m) : evaluates Z r' m := by
  have e : (fun j => Z j + (r j : Value)) = fun j => Z j + (r' j : Value) := by
    funext j
    by_cases hj : Z j = ⊥
    · simp [hj]
    rw [he _ hj]
  unfold evaluates at h ⊢
  rwa [← e]

variable {n n' : Counts} {b b' : Bits} {t s : Time} {y a i : ℤ} {d : ℕ}

lemma reward_line (hn : good n) (hst : s ≤ t) (hn' : good n') (b b' : Bits) (y a : ℤ) :
    ∀ᶠ q : ℕ in atTop, ∀ j, joint n (marks b) t s y a j ≠ ⊥ →
      reward (fieldOf n' b') s q j = rest n' (marks b') s j := by
  refine (joint_support hn hst (marks b) y a).eventually_all.mpr fun j _ => ?_
  filter_upwards [(rest_line hn' b' s j).2] with q hq
  rw [reward, fieldWord_box _ _ hn'.1, ← raw_word _ _ hn'.1]
  exact hq

/-- A pair in the set, with the same clocks after s, is an improvement. -/
lemma improved_of_raised (hn : good n) (hst : s ≤ t) (hy : 1 ≤ y) {x : ClockField} {h B : ℝ}
    (hp : prefixAt s x = prefixAt s (fieldOf n b))
    (hr : (fieldOf n b,x) ∈ raised t s y a i d ((B-1)*h)) : Improved n b x t s y a i d h B := by
  refine ⟨hp,?_⟩
  filter_upwards [hr, stable_race hn hst b hy a, stable_reward hn hst b y a] with q h₁ h₂ h₃
  obtain ⟨m,m',e,e',hm,hm',hs⟩ := h₁
  rw [h₂.1] at e e' hs
  have : m = best n (marks b) t y a :=
    evaluates_unique (evaluates_congr h₃ e) (joint_best hn hst (marks b) y a)
  subst this
  exact ⟨⟨m',e',hm,hm'⟩,fun j hj hd => (hs j hj hd).trans (h₃ j hj)⟩

/-- A counted site i whose score rises by more than the allowance h, when no
score rises by more than g and the scores from far sites do not change. -/
lemma raised_of_scores (hn : good n) (hn' : good n') (hst : s ≤ t) (hy : 1 ≤ y) {h g : ℝ}
    (hc : ((best n (marks b) t y a - h : ℝ) : WithBot ℝ) ≤ total n (marks b) t s y a i)
    (hi : rest n (marks b) s i + h < rest n' (marks b') s i)
    (hg : ∀ z, rest n' (marks b') s z ≤ rest n (marks b) s z + g)
    (hf : ∀ z : ℤ, (d:ℤ) ≤ |i-z| → rest n' (marks b') s z = rest n (marks b) s z) :
    (fieldOf n b,fieldOf n' b') ∈ raised t s y a i d g := by
  have e := joint_best hn hst (marks b) y a
  have e' := joint_value hn hst (marks b) y a (rest n' (marks b') s)
  change ∀ᶠ q : ℕ in atTop, Raise _ _ _ i d g
  filter_upwards [stable_race hn hst b hy a, stable_reward hn hst b y a,
    reward_line hn hst hn' b b' y a] with q h₂ h₃ h₄
  rw [h₂.1]
  refine ⟨_,_,evaluates_congr (fun j hj => (h₃ j hj).symm) e,
    evaluates_congr (fun j hj => (h₄ j hj).symm) e',?_,?_,fun j hj hd => ?_⟩
  · have k := evaluates_le e' i
    unfold total at hc
    rcases hZ : joint n (marks b) t s y a i with _ | c
    · rw [hZ] at hc
      exact absurd hc (not_le.2 (WithBot.bot_lt_coe _))
    · rw [hZ] at hc k
      have hc : best n (marks b) t y a - h ≤ c + rest n (marks b) s i := WithBot.coe_le_coe.1 hc
      have k := WithBot.coe_le_coe.1 k
      linarith
  · obtain ⟨j,hj⟩ := e'.1
    have k := evaluates_le e j
    dsimp only at hj
    rcases hZ : joint n (marks b) t s y a j with _ | c
    · rw [hZ] at hj
      exact absurd hj.symm WithBot.coe_ne_bot
    · rw [hZ] at hj k
      have hj := WithBot.coe_injective hj
      have k := WithBot.coe_le_coe.1 k
      have := hg j
      linarith
  · rw [h₄ j hj, h₃ j hj, hf j hd]

end TetrominoDeposition.Cell.LateReturn
