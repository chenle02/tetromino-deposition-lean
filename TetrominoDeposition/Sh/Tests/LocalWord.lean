/-
Le Chen. Chapter 20. Square launches evaluated on Cell.Competition words. Adapted
from Cell/ScheduleAnswer, SpatialWords and PowerConnectionSearch.
-/
module

public import TetrominoDeposition.Sh.Tests.PartsTarget
public import TetrominoDeposition.Sh.PathProof
public import TetrominoDeposition.Cell.CoverNumbers
public import TetrominoDeposition.Cell.Uncoloured

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Sh.AnchorTest

open Graphical
open Cell (Window initialWindow moveWindow)

universe u

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts}

open Cell Cell.Competition Cell.SpatialTest

variable {n : Counts} {s t : Time} {Λ : Finset ℤ} {i : ℤ} {k : ℕ}

def paidRow (z : Letter) (h : Profile ℝ) : Profile ℝ :=
  fun i => if i = z.1 then step 1 (cell z.2) 0 (fun c => h (z.1+c)) else h i

lemma paid_answer {w : Set Time} {L : List Key} (g : ListsWindow n Λ s t w L)
    (hn : regular n) (h : Profile ℝ) (i : ℤ) :
    Answer (step 1) (columns n Λ) (marks full) s h i w
      ((letters full L).foldr paidRow h i) := by
  induction L generalizing w i with
  | nil =>
    apply Answer.leaf
    intro u hu hc
    exact List.not_mem_nil (g.full _ _ hu (cover_iff.mp hc))
  | cons z J ih =>
    have ht := ih (g.tail hn)
    let v := (letters full J).foldr paidRow h
    change Answer _ _ _ _ _ _ _ (paidRow (z.1,full z) v i)
    by_cases he : i = z.1
    · subst i
      have ha := Answer.node (F:=step 1) (s:=s) (h:=h)
        (g.last hn full) (fun c => v (z.1+c)) (fun c _ => ht (z.1+c))
      rw [sub_self] at ha
      rw [paidRow,ite_eq_left rfl]
      exact ha
    · rw [show paidRow (z.1,full z) v i = v i from ite_eq_right he]
      exact (ht i).window (fun _ => g.same hn he)

lemma paid_word {L : List Key} (hn : good n) (hst : s ≤ t) (hL : schedule n Λ s t L)
    (hΛ : Finset.Icc (i - 4*k) (i + 4*k) ⊆ Λ) (hk : ¬ chain n s k i (Ioc s t))
    (h : Profile ℝ) :
    Sh.run 1 n full s h t i = (letters full L).foldr paidRow h i := by
  rw [← (paid_answer (hL.window hn.1) hn.1 h i).flow_eq (reads_step 1) (columns_good hn _).1]
  refine local_flow (reads_step 1) hn (marks full) s t hst i k hk _ _ _ _
    (columns_good hn Λ) (fun _ _ => rfl) ?_ t ⟨hst,le_rfl⟩
  intro a ha u _ g
  rw [abs_le] at ha
  exact fires_columns n (hΛ (Finset.mem_Icc.2 (by omega))) _ _ _

lemma short_route {cs : List ℤ} {x q : ℤ} {w : Set Time} (hr : Route n (marks full) s i w cs x q)
    (hd : ¬chain n s k i w) : cs.length < k := by
  induction hr generalizing k with
  | stop =>
    cases k
    · exact (hd trivial).elim
    · simp
  | @step z W r i g c l a p hu hf hit last read _ ih =>
    cases k with
    | zero => exact (hd trivial).elim
    | succ k =>
      have h : Last n (marks full) z W r i g := ⟨hu, hf, hit, last⟩
      exact Nat.succ_lt_succ (ih (h.shorter hd read))

def straight (n : Counts) (s t : Time) (u : ℝ) (i : ℤ) : ℝ :=
  Sh.run 1 n full s (initialLine u) t i - u*i

lemma straight_eq (hn : good n) (hst : s ≤ t) (i : ℤ) (u : ℝ) :
    straight n s t u i = Sh.score 1 n full i ⟨(s,t),hst⟩ .output u :=
  (scoreMaxima 1 ⟨zero_le_one,le_rfl⟩ n hn full i ⟨(s,t),hst⟩ u).1

lemma flat_short (hn : good n) (hst : s ≤ t) (hd : ¬chain n s k i (Ioc s t)) :
    straight n s t 0 i ≤ k := by
  obtain ⟨x,q,cs,⟨⟨p,hp⟩,hv⟩,he⟩ :=
    ((((pathMaxima 1 ⟨zero_le_one,le_rfl⟩).2 n hn full).2 s t hst i).2.2.2 (initialLine 0)).1
  rw [straight,he]
  simpa [initialLine,hv,reward] using (show (cs.length : ℝ) ≤ k by
    exact_mod_cast (short_route hp hd).le)

/-- The test is read on one word. It flags every excessive search and
otherwise checks the score itself. -/
lemma straight_local {A : Tag → Set Time} (hst : s ≤ t) (i : ℤ) (k : ℕ)
    (hA : ∀ p : Tag, p.1 ∈ Finset.Icc (i - 4*k) (i + 4*k) → Ioc s t ⊆ A p)
    (u μ r : ℝ) :
    ∃ F : Set ClockField, IsLocal A F ∧ ∀ n : Counts, good n →
      (fieldOf n full ∈ F ↔ chain n s k i (Ioc s t) ∨ r < |straight n s t u i - μ|) := by
  let D := Finset.Icc (i - 4*k) (i + 4*k)
  let bad := fun W : List Letter =>
    deep k i W ∨ r < |W.foldr paidRow (initialLine u) i - u*i - μ|
  refine ⟨_,words_local A s t D s t D (fun W _ => bad W),?_⟩
  intro n hn
  obtain ⟨L,hL,_⟩ := schedule_exists hn.1 s t D
  change bad (boxLetters s t D (region A (fieldOf n full))) ↔ _
  rw [word_read hn.1 full hst hA hL]
  unfold bad
  rw [← depth_word hn.1 full hL (Finset.Subset.refl _)]
  by_cases hd : chain n s k i (Ioc s t)
  · simp only [hd,true_or]
  rw [straight,paid_word hn hst hL (Finset.Subset.refl _) hd]

end TetrominoDeposition.Sh.AnchorTest
