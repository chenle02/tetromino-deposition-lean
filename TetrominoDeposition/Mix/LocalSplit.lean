/-
Le Chen. Independence for one process whose increments in the box come
from a second process.
-/
module

public import TetrominoDeposition.Mix.LocalTarget
public import TetrominoDeposition.Mix.BandPast
public import Mathlib.Probability.Independence.InfinitePi

@[expose] public section
noncomputable section

open Function Filter Set MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Mix

open Graphical (Counts Time)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- Independent variables may be grouped. This is the converse of `iIndepFun_uncurry'`. -/
lemma group_indep {ι κ β : Type*} [MeasurableSpace β] {X : ι → κ → Ω → β}
    (hX : ∀ i j, Measurable (X i j)) (h : iIndepFun (fun (p : ι × κ) ω => X p.1 p.2 ω) P) :
    iIndepFun (fun i ω j => X i j ω) P := by
  have := h.isProbabilityMeasure
  have (i : ι) (j : κ) : IsProbabilityMeasure (P.map (X i j)) :=
    (Measure.isProbabilityMeasure_map_iff (hX i j).aemeasurable).mpr inferInstance
  have hr (i : ι) : iIndepFun (X i) P :=
    h.precomp (g := fun j => (i,j)) fun _ _ he => congrArg Prod.snd he
  have hc : Measurable (MeasurableEquiv.curry ι κ β) := (MeasurableEquiv.curry ι κ β).measurable
  rw [iIndepFun_iff_map_fun_eq_infinitePi_map fun i => Measurable.of_eval fun j => hX i j]
  have e : (fun ω i j => X i j ω) =
      (MeasurableEquiv.curry ι κ β) ∘ fun ω (p : ι × κ) => X p.1 p.2 ω := rfl
  have l : P.map (fun ω (p : ι × κ) => X p.1 p.2 ω) =
      Measure.infinitePi fun p : ι × κ => P.map (X p.1 p.2) :=
    h.map_fun_eq_infinitePi_map fun p => hX p.1 p.2
  rw [e,← Measure.map_map hc (Measurable.of_eval fun p => hX p.1 p.2),l]
  refine (Measure.infinitePi_map_curry fun i j => P.map (X i j)).trans ?_
  congr 1
  funext i
  exact ((hr i).map_fun_eq_infinitePi_map (hX i)).symm

/-- The three pieces of an increment: before the box, in the box, after the box. The middle
one is read from the second process. -/
def piece {E : Type*} [Sub E] (A B : Time) (X X' : Time → Ω → E) (s t : Time) :
    Fin 3 → Ω → E
  | 0 => fun ω => X (min t A) ω - X (min s A) ω
  | 1 => fun ω => X' (clampTime A B t) ω - X' (clampTime A B s) ω
  | 2 => fun ω => X (max t B) ω - X (max s B) ω

lemma clamp_mono (A B : Time) : Monotone (clampTime A B) := fun _ _ h =>
  min_le_min_right _ (max_le_max_left _ h)

section Process

variable {E : Type*} [MeasurableSpace E] [Sub E] [MeasurableSub₂ E] {A B : Time}
  {X X' : Time → Ω → E}

lemma piece_measurable (hX : ∀ t, Measurable (X t)) (hX' : ∀ t, Measurable (X' t)) (s t : Time)
    (j : Fin 3) : Measurable (piece A B X X' s t j) := by
  fin_cases j
  · exact (hX _).sub (hX _)
  · exact (hX' _).sub (hX' _)
  · exact (hX _).sub (hX _)

/-- All pieces of all increments along a time sequence are independent. -/
lemma piece_indep (hAB : A ≤ B) (hX : ∀ t, Measurable (X t)) (hX' : ∀ t, Measurable (X' t))
    (h : HasIndepIncrements X P) (h' : HasIndepIncrements X' P)
    (hi : IndepFun (fun ω t => X t ω) (fun ω t => X' t ω) P) {k : ℕ} {τ : Fin (k+1) → Time}
    (hτ : Monotone τ) :
    iIndepFun (fun (p : Fin k × Fin 3) ω =>
      piece A B X X' (τ p.1.castSucc) (τ p.1.succ) p.2 ω) P := by
  -- one sequence for the first process, one for the second
  let ρ : ℕ → Time := fun j => τ ⟨min j k,by omega⟩
  have hρ : Monotone ρ := fun i j hij => hτ (by
    simp only [Fin.mk_le_mk]
    omega)
  let σ : ℕ → Time := fun j => if j ≤ k then min (ρ j) A else max (ρ (j-(k+1))) B
  have hσ : Monotone σ := by
    intro i j hij
    simp only [σ]
    split_ifs with h1 h2 h2
    · exact min_le_min_right _ (hρ hij)
    · exact (min_le_right _ _).trans (hAB.trans (le_max_right _ _))
    · omega
    · exact max_le_max_right _ (hρ (by omega))
  let G : Bool → ℕ → Ω → E := fun b j ω => cond b
    (X' (clampTime A B (ρ (j+1))) ω - X' (clampTime A B (ρ j)) ω) (X (σ (j+1)) ω - X (σ j) ω)
  have hG (b : Bool) (j : ℕ) : Measurable (G b j) := by
    cases b
    · exact (hX _).sub (hX _)
    · exact (hX' _).sub (hX' _)
  have := (h.nat hσ).isProbabilityMeasure
  have two : iIndepFun (fun b ω => (G b · ω)) P := by
    refine pair_indep (X := fun b ω => (G b · ω)) ?_
    exact hi.comp (φ := fun f j => f (σ (j+1)) - f (σ j))
      (ψ := fun f j => f (clampTime A B (ρ (j+1))) - f (clampTime A B (ρ j)))
      (Measurable.of_eval fun j => (measurable_pi_apply (σ (j+1))).sub
        (measurable_pi_apply (σ j)))
      (Measurable.of_eval fun j => (measurable_pi_apply (clampTime A B (ρ (j+1)))).sub
        (measurable_pi_apply (clampTime A B (ρ j))))
  have all := iIndepFun_uncurry' hG two fun b => by
    cases b
    · exact h.nat hσ
    · exact h'.nat ((clamp_mono A B).comp hρ)
  let g : Fin k × Fin 3 → Bool × ℕ := fun p => match p.2 with
    | 0 => (false,p.1)
    | 1 => (true,p.1)
    | 2 => (false,k+1+p.1)
  have hg : Injective g := by
    rintro ⟨i,a⟩ ⟨j,b⟩ he
    have h1 := i.2
    have h2 := j.2
    have e1 := congrArg Prod.fst he
    have e2 := congrArg Prod.snd he
    fin_cases a <;> fin_cases b <;> dsimp [g] at e1 e2 <;>
      first
      | exact absurd e1 (by decide)
      | (obtain rfl : i = j := Fin.ext (by omega)
         rfl)
      | (exfalso; omega)
  convert all.precomp hg using 1
  funext ⟨i,a⟩ ω
  have h1 := i.2
  have r0 : ρ i = τ i.castSucc := congrArg τ (Fin.ext (by simp))
  have r1 : ρ (i+1) = τ i.succ := congrArg τ (Fin.ext (by simp))
  fin_cases a
  · have s0 : σ i = min (ρ i) A := ite_eq_left (by omega)
    have s1 : σ (i+1) = min (ρ (i+1)) A := ite_eq_left (by omega)
    simp [g,G,piece,s0,s1,r0,r1]
  · simp [g,G,piece,r0,r1]
  · have s0 : σ (k+1+i) = max (ρ i) B := by
      rw [show ρ i = ρ (k+1+i-(k+1)) by congr 1; omega]
      exact ite_eq_right (by omega)
    have s1 : σ (k+1+i+1) = max (ρ (i+1)) B := by
      rw [show ρ (i+1) = ρ (k+1+i+1-(k+1)) by congr 1; omega]
      exact ite_eq_right (by omega)
    simp [g,G,piece,s0,s1,r0,r1]

/-- The three pieces of one increment are independent. -/
lemma piece_three (hAB : A ≤ B) (hX : ∀ t, Measurable (X t)) (hX' : ∀ t, Measurable (X' t))
    (h : HasIndepIncrements X P) (h' : HasIndepIncrements X' P)
    (hi : IndepFun (fun ω t => X t ω) (fun ω t => X' t ω) P) {s t : Time} (hst : s ≤ t) :
    iIndepFun (piece A B X X' s t) P := by
  have hτ : Monotone (![s,t] : Fin 2 → Time) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  exact (piece_indep hAB hX hX' h h' hi hτ).precomp (g := fun j : Fin 3 => ((0 : Fin 1),j))
    fun _ _ he => congrArg Prod.snd he

/-- A process whose increments are the sums of the pieces has independent increments. -/
lemma pieces_increments [Add E] [MeasurableAdd₂ E] (hAB : A ≤ B) (hX : ∀ t, Measurable (X t))
    (hX' : ∀ t, Measurable (X' t)) (h : HasIndepIncrements X P) (h' : HasIndepIncrements X' P)
    (hi : IndepFun (fun ω t => X t ω) (fun ω t => X' t ω) P) {V : Time → Ω → E}
    (hV : ∀ s t, s ≤ t → (fun ω => V t ω - V s ω) =ᵐ[P] fun ω =>
      piece A B X X' s t 0 ω + piece A B X X' s t 1 ω + piece A B X X' s t 2 ω) :
    HasIndepIncrements V P := by
  intro k τ hτ
  have hq0 := piece_indep hAB hX hX' h h' hi hτ
  have := hq0.isProbabilityMeasure
  have hq := group_indep (X := fun (i : Fin k) (j : Fin 3) =>
    piece A B X X' (τ i.castSucc) (τ i.succ) j) (fun i j => piece_measurable hX hX' _ _ j)
    hq0
  refine (hq.comp (fun _ (f : Fin 3 → E) => f 0 + f 1 + f 2) fun _ =>
    ((measurable_pi_apply 0).add (measurable_pi_apply 1)).add (measurable_pi_apply 2)).congr
    fun i => ?_
  exact (hV _ _ (hτ (Fin.castSucc_le_succ i))).symm

end Process

/-- Families over the sites: a function of two independent families, site by site. -/
lemma sites_indep {β γ : Type*} [MeasurableSpace β] [MeasurableSpace γ] {X X' : ℤ → Ω → β}
    (hX : ∀ i, Measurable (X i)) (hX' : ∀ i, Measurable (X' i)) (h : iIndepFun X P)
    (h' : iIndepFun X' P) (hi : IndepFun (fun ω i => X i ω) (fun ω i => X' i ω) P)
    {g : ℤ → β × β → γ} (hg : ∀ i, Measurable (g i)) :
    iIndepFun (fun i ω => g i (X i ω,X' i ω)) P := by
  have := h.isProbabilityMeasure
  let G : Bool → ℤ → Ω → β := fun b i => cond b (X' i) (X i)
  have hG (b : Bool) (i : ℤ) : Measurable (G b i) := by
    cases b
    · exact hX i
    · exact hX' i
  have all := iIndepFun_uncurry' hG (pair_indep (X := fun b ω => (G b · ω)) hi) fun b => by
    cases b
    · exact h
    · exact h'
  have hs := group_indep (X := fun (i : ℤ) (b : Bool) => G b i) (fun i b => hG b i)
    (all.precomp Prod.swap_injective)
  exact hs.comp (fun i (f : Bool → β) => g i (f false,f true)) fun i =>
    (hg i).comp ((measurable_pi_apply false).prodMk (measurable_pi_apply true))

end TetrominoDeposition.Mix
