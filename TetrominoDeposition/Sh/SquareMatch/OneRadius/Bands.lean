/- Le Chen. First and last encounters and the telescoping bound between them. -/
module

public import TetrominoDeposition.Sh.SquareMatch.OneRadius.Data
public import TetrominoDeposition.Exchange.MatchArrays

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Filter Function Set
open scoped Classical ENNReal

namespace TetrominoDeposition.Sh.SquareMatch.Join

open Shells Exchange Anchor
open Shells.Lines (Datum Allowed)
open Exchange.Match (stripStart stripSpan stripLines owner assigned seen hole)
open Cell (Tag fillAt)
open Shells.Variables (Scales Readers radius side assign)
open Cell (AxisZ Copies)
open Cuts (Data)

universe u

open Shells.Variables (time_mono earlier before_after)
variable {M U : Set ℝ} {r C H d B : ℝ} {P : Layer → ℝ} {a b : Layer}
  {σ a₀ a₁ : Fin 4 → ℝ} {F : Finset (Fin 4)}

def strips (r : ℝ) (i : Fin 4) : Set ℝ := Ioo (stripStart r i) (stripStart r i+stripSpan i*r)

lemma strips_lt {r : ℝ} (hr : 0 < r) (i j : Fin 4) (hij : i < j) :
    ∀ t ∈ strips r i, ∀ u ∈ strips r j, t < u := by
  intro t ht u hu
  have h1 := ht.2
  have h2 := hu.1
  fin_cases i <;> fin_cases j <;>
    first
    | exact absurd hij (by decide)
    | (simp [stripStart,stripSpan] at h1 h2; linarith)
def Mark (M : Set ℝ) (a : Layer) := IsLayer none a ∧ time a ∈ M

def Clear (U : Set ℝ) (a b : Layer) :=
  ∀ t, a ≤ before t → after t ≤ b → t ∉ U

def GapBound (M U : Set ℝ) (P : Layer → ℝ) (C : ℝ) :=
  ∀ a b, Mark M a → Mark M b → a ≤ b → Clear U a b → P a - C ≤ P b

def portionCost (P : Layer → ℝ) (a₀ a₁ : Fin 4 → ℝ) (i : Fin 4) :=
  P (after (a₁ i)) - P (before (a₀ i))

structure Portions (r : ℝ) (U : Set ℝ) (F : Finset (Fin 4)) (a₀ a₁ : Fin 4 → ℝ) : Prop where
  first : ∀ i ∈ F, a₀ i ∈ U ∩ strips r i
  last : ∀ i ∈ F, a₁ i ∈ U ∩ strips r i
  bounds : ∀ i ∈ F, ∀ t ∈ U ∩ strips r i, t ∈ Icc (a₀ i) (a₁ i)

lemma portions (r : ℝ) (hU : U.Finite) (hin : ∀ t ∈ U, ∃ i, t ∈ strips r i) :
    ∃ F a₀ a₁, Portions r U F a₀ a₁ ∧ ∀ t ∈ U, ∃ i ∈ F, t ∈ strips r i := by
  let F := Finset.univ.filter fun i => (U ∩ strips r i).Nonempty
  have hf (i) (hi : i ∈ F) := (Finset.mem_filter.mp hi).2
  have he (i) (hi : i ∈ F) :
      ∃ x y, x ∈ U ∩ strips r i ∧ y ∈ U ∩ strips r i ∧
        ∀ t ∈ U ∩ strips r i, t ∈ Icc x y := by
    obtain ⟨x,hx,mx⟩ := (hU.inter_of_left (strips r i)).exists_minimalFor id _ (hf i hi)
    obtain ⟨y,hy,my⟩ := (hU.inter_of_left (strips r i)).exists_maximalFor id _ (hf i hi)
    exact ⟨x,y,hx,hy,fun t h => ⟨(le_total x t).elim id (fun ht => mx h ht),
      (le_total t y).elim id (fun ht => my h ht)⟩⟩
  choose! a₀ a₁ h using he
  refine ⟨F,a₀,a₁,⟨fun i hi => (h i hi).1,fun i hi => (h i hi).2.1,
    fun i hi => (h i hi).2.2⟩,?_⟩
  intro t ht
  obtain ⟨i,hi⟩ := hin t ht
  exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,t,ht,hi⟩,hi⟩

lemma no_back {x y : ℝ} (h : after x ≤ before y) : x < y := by
  exact lt_of_le_of_ne (time_mono h) (by intro he; subst y; exact (before_after x).not_ge h)

lemma telescope (hr : 0 < r) (hg : GapBound M U P C) (hm : U ⊆ M)
    (hp : Portions r U F a₀ a₁) (hb : Mark M b)
    (hu : ∀ t ∈ U, after t ≤ b) (l : List (Fin 4)) (hl : l.Pairwise (· < ·))
    (hf : ∀ i ∈ l, i ∈ F) (ha : Mark M a) (hab : a ≤ b)
    (hlo : ∀ i ∈ l, a ≤ before (a₀ i))
    (hc : ∀ t ∈ U, a ≤ before t → ∃ i ∈ l, t ∈ strips r i) :
    P a + (l.map (portionCost P a₀ a₁)).sum - (l.length+1:ℝ)*C ≤ P b := by
  induction l generalizing a with
  | nil =>
    have h := hg a b ha hb hab fun t hl _ ht => by simpa using hc t ht hl
    simpa using h
  | cons i l ih =>
    obtain ⟨hi,hl⟩ := List.pairwise_cons.mp hl
    have hF := hf i (by simp)
    have h₀ := hp.first i hF
    have h₁ := hp.last i hF
    have hn : Mark M (before (a₀ i)) := ⟨.inl rfl,hm h₀.1⟩
    have hn' : Mark M (after (a₁ i)) := ⟨.inr (.inl rfl),hm h₁.1⟩
    have hclear : Clear U a (before (a₀ i)) := by
      intro t h₁ h₂ ht
      obtain ⟨j,hj,hj'⟩ := hc t ht h₁
      rcases List.mem_cons.mp hj with rfl|hj
      · exact (no_back h₂).not_ge (hp.bounds _ hF t ⟨ht,hj'⟩).1
      exact (no_back h₂).not_ge (strips_lt hr i j (hi j hj) _ h₀.2 t hj').le
    have hrest := ih hl (fun j hj => hf j (List.mem_cons_of_mem _ hj)) hn' (hu _ h₁.1)
    have hh := hg _ _ ha hn (hlo i (by simp)) hclear
    have hnxt : ∀ j ∈ l, after (a₁ i) ≤ before (a₀ j) := by
      intro j hj
      exact (earlier (a := after (a₁ i)) (b := before (a₀ j)) (strips_lt hr i j (hi j hj)
        _ h₁.2 _ (hp.first j (hf j (by simp [hj]))).2)).le
    have hstep : a ≤ after (a₁ i) := (hlo _ (by simp)).trans (Prod.Lex.toLex_mono
      ⟨(hp.bounds i hF _ h₁).1,show (0 : Fin 3) ≤ 2 by decide⟩)
    specialize hrest hnxt (by
      intro t ht ht'
      obtain ⟨j,hj,hj'⟩ := hc t ht (hstep.trans ht')
      rcases List.mem_cons.mp hj with rfl|hj
      · exact ((no_back ht').not_ge (hp.bounds _ hF t ⟨ht,hj'⟩).2).elim
      exact ⟨j,hj,hj'⟩)
    simp only [List.length_cons,List.map_cons,List.sum_cons,Nat.cast_add,Nat.cast_one]
    unfold portionCost at *
    linarith

end TetrominoDeposition.Sh.SquareMatch.Join
