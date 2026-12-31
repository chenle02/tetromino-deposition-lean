/-
Le Chen. T:goe-flat, step 1: independent environments glued along the columns. Each
column takes its clock and its bits from one of finitely many independent environments. The
glued environment is again an environment of marked clocks. Book, Chapter 18, L:goe-coupling.
-/
module

public import TetrominoDeposition.Goe.CandidateTarget
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.MeasureTheory.Constructions.Pi
import TetrominoDeposition.Cell.SiteRows

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set
open scoped NNReal

namespace TetrominoDeposition.Goe

open Graphical (Counts)
open Cell (siteBits)

/-- Joint independence depends on the joint law only. -/
lemma independent_of_ident {ι S S' : Type*} [MeasurableSpace S] [MeasurableSpace S']
    {P : Measure S} {Q : Measure S'} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {E : ι → Type*} [∀ i, MeasurableSpace (E i)] {X : ∀ i, S → E i} {Y : ∀ i, S' → E i}
    (mX : ∀ i, Measurable (X i)) (mY : ∀ i, Measurable (Y i))
    (h : IdentDistrib (fun ω i => X i ω) (fun ω i => Y i ω) P Q) (hX : iIndepFun X P) :
    iIndepFun Y Q := by
  rw [iIndepFun_iff_map_fun_eq_infinitePi_map mY, ← h.map_eq,
    (iIndepFun_iff_map_fun_eq_infinitePi_map mX).1 hX]
  congr 1
  funext i
  exact (h.comp (measurable_pi_apply i)).map_eq

variable {T T' : Type} [MeasurableSpace T] [MeasurableSpace T'] {μ : Measure T} {ν : Measure T'}
  [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {α : unitInterval}
  {N : T → Counts} {A : T → Cell.Bits} {N' : T' → Counts} {A' : T' → Cell.Bits}

/-- Clocks and bits with the law of an environment, and with regular paths, are one. -/
theorem marked_of_ident (h : MarkedClocks α μ N A) (mN : Measurable N') (mA : Measurable A')
    (reg : ∀ᵐ ω ∂ν, ∀ i, N' ω i 0 = 0 ∧ Monotone (N' ω i) ∧ IsCadlag (N' ω i))
    (id : IdentDistrib (fun ω => (N ω, A ω)) (fun ω => (N' ω, A' ω)) μ ν) :
    MarkedClocks α ν N' A' := by
  obtain ⟨⟨hm, -, hi, hj, hl⟩, hb, hn, hu, hv⟩ := h
  have c : IdentDistrib N N' μ ν := id.comp measurable_fst
  have b : IdentDistrib A A' μ ν := id.comp measurable_snd
  have coord (i : ℤ) (t : ℝ≥0) : Measurable fun f : Counts => f i t :=
    (measurable_pi_apply t).comp (measurable_pi_apply i)
  refine ⟨⟨mN, reg, ?_, fun i n t ht => ?_, fun i s t hst => ⟨?_, ?_⟩⟩, mA, ?_, ?_,
    fun j => ⟨?_, ?_⟩⟩
  · exact independent_of_ident (fun i => hm.eval) (fun i => mN.eval) c hi
  · refine independent_of_ident (fun k => ?_) (fun k => ?_) ?_ (hj i n t ht)
    · exact hm.eval.eval.sub hm.eval.eval
    · exact mN.eval.eval.sub mN.eval.eval
    · exact c.comp (u := fun (f : Counts) (k : Fin n) => f i (t k.succ) - f i (t k.castSucc))
        (measurable_pi_iff.2 fun k => Measurable.sub (coord i _) (coord i _))
  · exact (mN.eval.eval.sub mN.eval.eval).aemeasurable
  · rw [← (hl i s t hst).map_eq]
    exact ((c.comp (u := fun f : Counts => f i t - f i s)
      (Measurable.sub (coord i t) (coord i s))).map_eq).symm
  · exact (indepFun_iff_map_prod_eq_prod_map_map mN.aemeasurable mA.aemeasurable).2 (by
      rw [← id.map_eq, ← c.map_eq, ← b.map_eq]
      exact (indepFun_iff_map_prod_eq_prod_map_map hm.aemeasurable hb.aemeasurable).1 hn)
  · exact independent_of_ident (fun i => hb.eval) (fun i => mA.eval) b hu
  · exact mA.eval.aemeasurable
  · rw [← (hv j).map_eq]
    exact ((b.comp (measurable_pi_apply j)).map_eq).symm

variable {O : Type} [Fintype O]

/-- The clock of the column c is taken from the environment sel c. -/
def glueCounts (sel : ℤ → O) (N : T → Counts) (e : O → T) : Counts := fun c => N (e (sel c)) c

/-- The bits of the column c are taken from the environment sel c. -/
def glueBits (sel : ℤ → O) (A : T → Cell.Bits) (e : O → T) : Cell.Bits :=
  fun p => A (e (sel p.1)) p

/-- One environment of the product. -/
theorem marked_eval (h : MarkedClocks α μ N A) (o : O) :
    MarkedClocks α (Measure.pi fun _ : O => μ) (fun e => N (e o)) (fun e => A (e o)) := by
  have p := measurePreserving_eval (fun _ : O => μ) o
  refine marked_of_ident h (h.1.1.comp p.measurable) (h.2.1.comp p.measurable)
    (p.quasiMeasurePreserving.ae h.1.2.1) ⟨(h.1.1.prodMk h.2.1).aemeasurable,
      ((h.1.1.prodMk h.2.1).comp p.measurable).aemeasurable, ?_⟩
  change _ = Measure.map ((fun ω => (N ω, A ω)) ∘ fun e : O → T => e o) _
  rw [← Measure.map_map (h.1.1.prodMk h.2.1) (measurable_pi_apply o)]
  exact congrArg _ p.map_eq.symm

/-- The glued environment is an environment. -/
theorem marked_glue (h : MarkedClocks α μ N A) (sel : ℤ → O) :
    MarkedClocks α (Measure.pi fun _ : O => μ) (glueCounts sel N) (glueBits sel A) := by
  classical
  let ρ : Measure (O → T) := Measure.pi fun _ => μ
  let row (c : ℤ) (ω : T) : (ℝ≥0 → ℕ) × (ℕ → Bool) := (N ω c, siteBits (A ω) c)
  have mrow (c : ℤ) : Measurable (row c) :=
    h.1.1.eval.prodMk ((Cell.siteBits_meas.comp h.2.1).eval)
  have p (o : O) := measurePreserving_eval (fun _ : O => μ) o
  have rows : iIndepFun (fun (c : ℤ) (e : O → T) => row c (e (sel c))) ρ := by
    have r1 : iIndepFun (fun (o : O) (e : O → T) (c : ℤ) => row c (e o)) ρ :=
      iIndepFun_pi (X := fun _ ω c => row c ω)
        fun _ => (measurable_pi_iff.2 mrow).aemeasurable
    have r2 := Cell.independent_array (X := fun (o : O) (c : ℤ) (e : O → T) => row c (e o))
      (fun o c => (mrow c).comp (measurable_pi_apply o)) r1
      fun o => Cell.site_inputs (marked_eval h o)
    exact r2.precomp (g := fun c : ℤ => (sel c, c)) fun c d hcd => (Prod.ext_iff.1 hcd).2
  have key : IdentDistrib (fun ω c => row c ω) (fun (e : O → T) c => row c (e (sel c))) μ ρ := by
    refine ⟨(measurable_pi_iff.2 mrow).aemeasurable, (measurable_pi_iff.2 fun c =>
      (mrow c).comp (measurable_pi_apply _)).aemeasurable, ?_⟩
    refine ((Cell.site_inputs h).map_fun_eq_infinitePi_map mrow).trans (Eq.trans ?_
      (rows.map_fun_eq_infinitePi_map
        fun c => (mrow c).comp (measurable_pi_apply (sel c))).symm)
    congr 1
    funext c
    rw [← Measure.map_map (mrow c) (measurable_pi_apply (sel c))]
    exact congrArg _ (p (sel c)).map_eq.symm
  have back : Measurable fun r : ℤ → (ℝ≥0 → ℕ) × (ℕ → Bool) =>
      ((fun c => (r c).1, fun q => (r q.1).2 q.2) : Counts × Cell.Bits) :=
    (measurable_pi_iff.2 fun c => (measurable_pi_apply c).fst).prodMk
      (measurable_pi_iff.2 fun q => (measurable_pi_apply q.1).snd.eval)
  refine marked_of_ident h (measurable_pi_iff.2 fun c => ?_) (measurable_pi_iff.2 fun q => ?_)
    ?_ (key.comp back)
  · exact h.1.1.eval.comp (measurable_pi_apply (sel c))
  · exact h.2.1.eval.comp (measurable_pi_apply (sel q.1))
  · have : ∀ᵐ e ∂ρ, ∀ o, ∀ i, N (e o) i 0 = 0 ∧ Monotone (N (e o) i) ∧ IsCadlag (N (e o) i) :=
      ae_all_iff.2 fun o => (p o).quasiMeasurePreserving.ae h.1.2.1
    exact this.mono fun e he i => he (sel i) i

/-- The environments of the product are independent. -/
lemma independent_eval : iIndepFun (fun (o : O) (e : O → T) => e o) (Measure.pi fun _ => μ) :=
  iIndepFun_pi (X := fun _ ω => ω) fun _ => aemeasurable_id

end TetrominoDeposition.Goe
