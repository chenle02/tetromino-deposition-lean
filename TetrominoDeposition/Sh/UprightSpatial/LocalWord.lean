/- Le Chen. I5, Chapter 20. Adapted from SQ1 Q6, Sh/Tests/LocalWord.lean. -/
module

public import TetrominoDeposition.Sh.UprightSpatial.Target
public import TetrominoDeposition.Sh.PathProof
public import TetrominoDeposition.Cell.CoverNumbers
public import TetrominoDeposition.Cell.Uncoloured

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Sh.Upright.BarTest

open Graphical
open Cell (Window initialWindow moveWindow)

universe u

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts}

open Cell Cell.Competition Cell.SpatialTest

variable {n : Counts} {s t : Time} {Λ : Finset ℤ} {i : ℤ} {k : ℕ}

def paidRow (z : Letter) (h : Profile ℝ) : Profile ℝ :=
  fun i => if i = z.1 then step (3/4) (cell z.2) 0 (fun c => h (z.1+c)) else h i

lemma paid_answer {w : Set Time} {L : List Key} (g : ListsWindow n Λ s t w L)
    (hn : regular n) (h : Profile ℝ) (i : ℤ) :
    Answer (step (3/4)) (columns n Λ) (marks full) s h i w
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
      have ha := Answer.node (F:=step (3/4)) (s:=s) (h:=h)
        (g.last hn full) (fun c => v (z.1+c)) (fun c _ => ht (z.1+c))
      rw [sub_self] at ha
      rw [paidRow,ite_eq_left rfl]
      exact ha
    · rw [show paidRow (z.1,full z) v i = v i from ite_eq_right he]
      exact (ht i).window (fun _ => g.same hn he)

lemma paid_word {L : List Key} (hn : good n) (hst : s ≤ t) (hL : schedule n Λ s t L)
    (hΛ : Finset.Icc (i - 4*k) (i + 4*k) ⊆ Λ) (hk : ¬ chain n s k i (Ioc s t))
    (h : Profile ℝ) :
    Sh.run (3/4) n full s h t i = (letters full L).foldr paidRow h i := by
  rw [← (paid_answer (hL.window hn.1) hn.1 h i).flow_eq (reads_step (3/4)) (columns_good hn _).1]
  refine local_flow (reads_step (3/4)) hn (marks full) s t hst i k hk _ _ _ _
    (columns_good hn Λ) (fun _ _ => rfl) ?_ t ⟨hst,le_rfl⟩
  intro a ha u _ g
  rw [abs_le] at ha
  exact fires_columns n (hΛ (Finset.mem_Icc.2 (by omega))) _ _ _

def straight (n : Counts) (s t : Time) (u : ℝ) (i : ℤ) : ℝ :=
  Sh.run (3/4) n full s (initialLine u) t i - u*i

lemma straight_eq (hn : good n) (hst : s ≤ t) (i : ℤ) (u : ℝ) :
    straight n s t u i = Sh.score (3/4) n full i ⟨(s,t),hst⟩ .output u :=
  (scoreMaxima (3/4) (by constructor <;> norm_num) n hn full i ⟨(s,t),hst⟩ u).1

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

end TetrominoDeposition.Sh.Upright.BarTest
