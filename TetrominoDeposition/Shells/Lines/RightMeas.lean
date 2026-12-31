/-
Le Chen. X09: to be the right collection is a measurable event in the clocks, the lines, the
seeds and the collection together. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Lines.RightTarget
public import TetrominoDeposition.Shells.Lines.LineMeas

@[expose] public section
noncomputable section

open MeasureTheory Function Set

namespace TetrominoDeposition.Shells.Lines

open Insertion

variable {I : Type} [Fintype I] [DecidableEq I] {k₀ K : ℕ} {pick : Datum → ℕ → Bool → I}

omit [Fintype I] in
/-- The boxes of the lines depend measurably on them. -/
theorem picked_meas [Finite I] (hp : ∀ n e i, MeasurableSet {l | pick l n e = i})
    (e : Fin k₀ → Fin K → Bool) (J : Finset I) :
    MeasurableSet {l : Fin k₀ → Datum | J = picked pick l e} := by
  have he : {l : Fin k₀ → Datum | J = picked pick l e} =
      ⋃ c : Fin k₀ × Fin K → I, ⋃ (_ : J = Finset.univ.image c),
        ⋂ q : Fin k₀ × Fin K, {l | pick (l q.1) q.2 (e q.1 q.2) = c q} := by
    ext l
    simp only [mem_iUnion,mem_iInter,exists_prop]
    constructor
    · exact fun h => ⟨fun q => pick (l q.1) q.2 (e q.1 q.2),h,fun q => rfl⟩
    · rintro ⟨c,h,hc⟩
      have hc' : (fun q : Fin k₀ × Fin K => pick (l q.1) q.2 (e q.1 q.2)) = c := funext hc
      change J = Finset.univ.image _
      rw [hc']
      exact h
  rw [he]
  exact MeasurableSet.iUnion fun c => MeasurableSet.iUnion fun _ => MeasurableSet.iInter fun q =>
    (hp q.2 (e q.1 q.2) (c q)).preimage (measurable_pi_apply q.1)

omit [Fintype I] [DecidableEq I] in
theorem comp_meas {W : Type*} [MeasurableSpace W] {c : Clock × Seeds I → Clock}
    (hc : Measurable c) {X : W → Clock} {u : W → Seeds I} (hX : Measurable X)
    (hu : Measurable u) : Measurable fun w => c (X w,u w) :=
  hc.comp (hX.prodMk hu)

/-- The same for one collection J, with any measurable change c in the place of its own. -/
theorem right_one (hp : ∀ n e i, MeasurableSet {l | pick l n e = i}) (a s v w g d t : ℝ)
    {y : Datum → ℕ → ℤ} {T : Datum → ℕ → ℝ} (hy : ∀ n, Measurable fun l => y l n)
    (hT : ∀ n, Measurable fun l => T l n) {c : Clock × Seeds I → Clock} (hc : Measurable c)
    (J : Finset I) : MeasurableSet {q : Clock × (Fin k₀ → Datum) × Seeds I |
      ∃ e : Fin k₀ → Fin K → Bool, J = picked pick q.2.1 e ∧
        ∀ i n, e i n = true ↔ Test a s v w g d t y T (q.2.1 i) n (c (q.1,q.2.2)).1} := by
  have hX : Measurable fun q : Clock × (Fin k₀ → Datum) × Seeds I => c (q.1,q.2.2) :=
    comp_meas hc measurable_fst (measurable_snd.comp measurable_snd)
  have hl (i : Fin k₀) : Measurable fun q : Clock × (Fin k₀ → Datum) × Seeds I => q.2.1 i :=
    (measurable_pi_apply i).comp (measurable_fst.comp measurable_snd)
  have he : {q : Clock × (Fin k₀ → Datum) × Seeds I |
      ∃ e : Fin k₀ → Fin K → Bool, J = picked pick q.2.1 e ∧
        ∀ i n, e i n = true ↔ Test a s v w g d t y T (q.2.1 i) n (c (q.1,q.2.2)).1} =
      ⋃ e : Fin k₀ → Fin K → Bool, (fun q => q.2.1) ⁻¹' {l | J = picked pick l e} ∩
        ⋂ i : Fin k₀, ⋂ n : Fin K,
          {q | e i n = true ↔ Test a s v w g d t y T (q.2.1 i) n (c (q.1,q.2.2)).1} := by
    ext q
    simp only [mem_iUnion,mem_inter_iff,mem_iInter]
    exact Iff.rfl
  rw [he]
  refine MeasurableSet.iUnion fun e => ((picked_meas hp e J).preimage
    (measurable_fst.comp measurable_snd)).inter (MeasurableSet.iInter fun i =>
      MeasurableSet.iInter fun n => ?_)
  exact (MeasurableSet.const _).iff (line_reach_meas hX (hl i) w g d t ((hy 0).comp (hl i)) a s v n
    ((hy n).comp (hl i)) (((hT n).comp (hl i)).const_sub _).ceil)

theorem rightMeas.{u} : RightMeas.{u} := by
  intro I _ _ k₀ K pick a s v w g d t y T read k r o hs hp hy hT
  have hone (J : Finset I) : MeasurableSet {q : Clock × (Fin k₀ → Datum) × Seeds I |
      Right K pick (Test a s v w g d t y T) read k r o q.1 q.2.1 q.2.2 J} :=
    right_one hp a s v w g d t hy hT (act_at_meas hs o J) J
  have he : {q : Clock × (Fin k₀ → Datum) × Seeds I × Finset I |
      Right K pick (Test a s v w g d t y T) read k r o q.1 q.2.1 q.2.2.1 q.2.2.2} =
      ⋃ J : Finset I, (fun q => (q.1,q.2.1,q.2.2.1)) ⁻¹' {q : Clock × (Fin k₀ → Datum) × Seeds I |
        Right K pick (Test a s v w g d t y T) read k r o q.1 q.2.1 q.2.2 J} ∩
          (fun q => q.2.2.2) ⁻¹' {J} := by
    ext q
    simp only [mem_iUnion]
    exact ⟨fun h => ⟨_,h,rfl⟩,fun ⟨J,h,hJ⟩ => by
      have hJ' : q.2.2.2 = J := hJ
      subst hJ'
      exact h⟩
  rw [he]
  have h₁ : Measurable fun q : Clock × (Fin k₀ → Datum) × Seeds I × Finset I =>
      (q.1,q.2.1,q.2.2.1) :=
    measurable_fst.prodMk ((measurable_fst.comp measurable_snd).prodMk
      (measurable_fst.comp (measurable_snd.comp measurable_snd)))
  have h₂ : Measurable fun q : Clock × (Fin k₀ → Datum) × Seeds I × Finset I => q.2.2.2 :=
    measurable_snd.comp (measurable_snd.comp measurable_snd)
  exact MeasurableSet.iUnion fun J => (h₁ (hone J)).inter (h₂ trivial)

end TetrominoDeposition.Shells.Lines
