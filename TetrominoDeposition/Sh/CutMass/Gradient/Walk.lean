/- Le Chen. B2–B4. Uniform short connections and depth tails for D. -/
module

public import TetrominoDeposition.Sh.CutMass.Motion.Comparison
public import TetrominoDeposition.Cell.ConnectionBound
@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Filter
open scoped Classical

namespace TetrominoDeposition.Sh.Cuts.Parts

open Graphical Shells Anchor Exchange
open Shells.Variables (Scales radius)

universe u

namespace Gradient

open ProbabilityTheory Cell

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {d : ℝ} {a c : Time} {x y : ℤ} {k : ℕ}

/-- The constant-mark construction from Sh.Physical, for the axis
used to read the three ordinary moves. -/
lemma clock_inputs (h : Clocks P N) :
    Inputs (Measure.dirac (cell true)) P N (fun _ => marks full) := by
  refine ⟨h, measurable_const, indepFun_const_right _ _, ?_, fun _ => ?_⟩
  · obtain ⟨f, hf⟩ := Countable.exists_injective_nat (ℤ × ℕ)
    have hi := h.2.2.1.precomp (Int.ofNat_injective.comp hf)
    exact hi.comp (fun _ _ => cell true) (fun _ => measurable_const)
  · exact hasLaw_dirac_iff.mpr (ae_of_all _ fun _ => rfl)

def Fast (d : ℝ) : Prop :=
  ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (N : Ω → Counts), Clocks P N → ∀ (a : Time) (k : ℕ) (x y : ℤ),
      P.real {ω | passage (N ω) (marks full) a (a+k) x y < 0} ≤
        Real.exp (|((x-y : ℤ) : ℝ)| - d*k)

/-- Keep the rate in Cell.chance_bound outside the clock law. Its
trial probability is exp(−1) for this fixed mark. -/
theorem fast : ∃ d : ℝ, 0 < d ∧ Fast.{u} d := by
  let μ : Measure Mark := Measure.dirac (cell true)
  have hp : trialProb μ (cell true) = Real.exp (-1) := by
    simp [trialProb,μ,Measure.real]
  have hp₀ : 0 < trialProb μ (cell true) := hp.symm ▸ Real.exp_pos _
  have hp₁ : trialProb μ (cell true) ≤ 1 := by rw [hp,Real.exp_le_one_iff]; norm_num
  obtain ⟨δ,hδ,he⟩ := trial_rate hp₀ hp₁
  refine ⟨δ,hδ,?_⟩
  intro Ω _ P _ N hN a k x y
  have h := clock_inputs hN
  rw [miss_law h]
  induction k generalizing x y with
  | zero =>
    have hl : chance P N (fun _ => marks full) 0 x y ≤ 1 :=
      (measureReal_mono (subset_univ _)).trans_eq probReal_univ
    exact hl.trans (Real.one_le_exp_iff.mpr (by simp))
  | succ k ih =>
    by_cases eq : x = y
    · subst y
      exact (stay_free h k.succ x).trans (Real.exp_pos _).le
    obtain ⟨i,z,hs,had⟩ := move_anchor (show interacting (cell true) from Or.inl rfl) _ _ eq
    refine (missed_step h hs k y).trans ?_
    rw [← advance_decay he had k]
    exact add_le_add (mul_le_mul_of_nonneg_left (ih z y) hp₀.le)
      (mul_le_mul_of_nonneg_left (ih x y) (sub_nonneg.mpr hp₁))

lemma depth (h : Clocks P N) (hac : a ≤ c) (hk : 200*((c:ℝ)-a) ≤ k) (h₁ : 1 ≤ k) :
    P.real {ω | chain (N ω) a k y (Ioc a c)} ≤ Real.exp (-(k:ℝ)) :=
  ((depth_and_good h).1 a c hac y k h₁).2.trans
    (Sizes.factor_small (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hac)) hk)

/-- Only existence of a path is used from the passage. Its ordinary
square pay is nonnegative regardless of the value recorded in the passage. -/
lemma connect {m : Counts} (hm : good m) (hac : a ≤ c)
    (h : 0 ≤ passage m (marks full) a c x y) :
    ∃ p, path m (pre c) (pre a) p ∧ p.start = y ∧ p.finish = x := by
  have hw : (weightsAt m (marks full) a c x y).Nonempty := by
    by_contra he
    rw [passage,ite_eq_right he] at h
    exact (not_le_of_gt (WithBot.bot_lt_coe (0:ℤ))) h
  obtain ⟨v,cs,hcs⟩ := hw
  obtain ⟨p,hp,hy,hx,_⟩ := (moves_iff (cs := cs) (v := reward 1 cs)
    (i := y) (x := x) hm hac).mp ⟨⟨v,hcs⟩,rfl⟩
  exact ⟨p,hp,hy,hx⟩

lemma short {m : Counts} {p : History} (hm : good m) (hac : a ≤ c)
    (hp : path m (pre c) (pre a) p) (hstart : p.start = y)
    (h : ¬chain m a (k+1) y (Ioc a c)) : Anchor.pay p ≤ k := by
  have hw := (moves_iff hm hac).mpr ⟨p,hp,hstart,rfl,rfl,rfl⟩
  obtain ⟨v,hv⟩ := hw.1
  have hk : p.word.length ≤ k := le_of_not_gt (fun hgt =>
    h (Sizes.chain_short (Sizes.route_chain hv).1 hgt))
  simpa [History.word,Anchor.pay] using (Nat.cast_le (α := ℝ) |>.mpr hk)

end Gradient

end TetrominoDeposition.Sh.Cuts.Parts
