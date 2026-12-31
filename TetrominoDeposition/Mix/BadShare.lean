/-
Le Chen. The share of irregular words among the words with a vacancy. The vacancy letters have
total mass one, and the share exceeds 1/2 with at most twice the probability of an irregular
word.
-/
module

public import TetrominoDeposition.Mix.SubWindow
public import TetrominoDeposition.Mix.QuietClosure
public import TetrominoDeposition.Mix.LettersClosure
public import TetrominoDeposition.Mix.RegularClosure

@[expose] public section
noncomputable section

open MeasureTheory

namespace TetrominoDeposition.Mix

open Graphical Cell Competition

universe v

variable {Ω : Type v} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Bits} {α : unitInterval} {s t : Time} {K : ℕ} [NeZero K]

omit [NeZero K] in
lemma mass_summable (h : Time) : Summable fun X : List (Label (K+1)) => wordMass α h X := by
  simpa [misses] using (misses_mass (H:=K+1) (α:=α) h ∅).summable

/-- The probability of one word of a window. -/
lemma word_law (g : MarkedClocks α P N B) (hst : s ≤ t) (d : ℤ) (W : List (Label K)) :
    P.real {ω | windowWord d K (N ω) (B ω) s t = W} = wordMass α (t-s) W := by
  classical
  rw [window_sum g hst (· = W),tsum_ite_eq]

omit [NeZero K] in
/-- The mass of the irregular words, by words and by shapes. -/
lemma irregular_mass (g : MarkedClocks α P N B) (hst : s ≤ t) (Λ r : ℝ) :
    ∑' X : List (Label (K+1)), {X | ¬ RegularShape Λ r (shape X)}.indicator
        (wordMass α (t-s)) X =
      ∑' σ : Shape (ZMod (K+1)), {σ | ¬ RegularShape Λ r σ}.indicator (shapeMass α (t-s)) σ := by
  classical
  let F : Ω → List (Label (K+1)) := fun ω => windowWord 0 (K+1) (N ω) (B ω) s t
  have hm (W : List (Label (K+1))) : MeasurableSet {ω | F ω = W} := by
    let : MeasurableSpace (List (Label (K+1))) := ⊤
    have : MeasurableSingletonClass (List (Label (K+1))) := ⟨fun _ => trivial⟩
    obtain ⟨_,hm,-⟩ := (windowWords.{v} 0 (K+1) s t t hst le_rfl).2 α Ω P N B g
    exact hm (measurableSet_singleton W)
  have h₁ := shape_law (C:=Set.univ) (c:=1) MeasurableSet.univ hm
    (fun W => by simpa only [Set.mem_univ,true_and,one_mul] using word_law g hst 0 W)
    {σ | ¬ RegularShape Λ r σ}
  have h₂ := window_sum (a:=0) (H:=K+1) g hst fun X => ¬ RegularShape Λ r (shape X)
  simp only [Set.mem_univ,true_and,one_mul,Set.mem_ofPred_eq] at h₁
  rw [← h₁]
  refine Eq.trans (tsum_congr fun X => ?_) h₂.symm
  simp only [Set.indicator_apply,Set.mem_ofPred_eq]

/-- **share_tail.** -/
theorem share_tail (g : MarkedClocks α P N B) (hst : s ≤ t) (d : ℤ) (Λ r : ℝ) :
    P.real {ω | 1/2 < badShare α (t-s) Λ r K (windowWord d K (N ω) (B ω) s t)} ≤
      2*∑' σ : Shape (ZMod (K+1)), {σ | ¬ RegularShape Λ r σ}.indicator (shapeMass α (t-s)) σ := by
  classical
  let f : List (Label (K+1)) → ℝ := {X | ¬ RegularShape Λ r (shape X)}.indicator (wordMass α (t-s))
  have hf (X : List (Label (K+1))) : 0 ≤ f X :=
    Set.indicator_nonneg (fun X _ => word_nonneg _ X) X
  have hs : Summable f := (mass_summable _).indicator _
  have key := hs.hasSum.tsum_fiberwise (dropVacancy K)
  let q : List (Label K) → ℝ := fun x => ∑' X : dropVacancy K ⁻¹' {x}, f X
  have hq (x : List (Label K)) : q x = ∑' X : List (Label (K+1)), {X | dropVacancy K X = x ∧
      ¬ RegularShape Λ r (shape X)}.indicator (wordMass α (t-s)) X := by
    change ∑' X : dropVacancy K ⁻¹' {x}, f X = _
    rw [tsum_subtype (dropVacancy K ⁻¹' {x}) f]
    refine tsum_congr fun X => ?_
    simp only [f,Set.indicator_indicator]
    rfl
  have hq₀ (x : List (Label K)) : 0 ≤ q x := tsum_nonneg fun X => hf X
  rw [window_sum g hst fun x => 1/2 < badShare α (t-s) Λ r K x,← irregular_mass g hst]
  have hcmp (x : List (Label K)) :
      (if 1/2 < badShare α (t-s) Λ r K x then wordMass α (t-s) x else 0) ≤ 2*q x := by
    have h₀ := word_nonneg (α:=α) (t-s) x
    have := hq₀ x
    split_ifs with hx
    · unfold badShare at hx
      rw [← hq] at hx
      rcases h₀.eq_or_lt with h|h
      · rw [← h]
        positivity
      · rw [lt_div_iff₀ h] at hx
        linarith
    · positivity
  have hk := key.mul_left 2
  refine (Summable.tsum_le_tsum hcmp (hk.summable.of_nonneg_of_le (fun x => ?_) hcmp)
    hk.summable).trans hk.tsum_eq.le
  split_ifs
  exacts [word_nonneg _ x,le_rfl]

omit [NeZero K] in
lemma drop_labels (X : List (Label (K+1))) :
    dropVacancy K X = (X.map (locateLabel 0)).filterMap (siteLabel (-1) K) := by
  unfold dropVacancy
  rw [List.filterMap_map]
  congr 1
  funext z
  have hz := z.1.val_lt
  have e : (0+(z.1.val:ℤ)- -1-1).toNat = z.1.val := by omega
  simp only [Function.comp_apply,locateLabel,siteLabel,e]
  refine if_congr ?_ rfl rfl
  omega

/-- **vacancy_sum.** The words with a vacancy over a word x of the ordinary sites have together
the mass of x. -/
theorem vacancy_sum (g : MarkedClocks α P N B) (hst : s ≤ t) (x : List (Label K)) :
    ∑' X : List (Label (K+1)), {X | dropVacancy K X = x}.indicator (wordMass α (t-s)) X =
      wordMass α (t-s) x := by
  classical
  have h := window_sum (a:=0) (H:=K+1) g hst fun X => dropVacancy K X = x
  rw [← word_law g hst (-1+1) x]
  refine Eq.trans (tsum_congr fun X => ?_) (h.symm.trans (measureReal_congr ?_))
  · simp only [Set.indicator_apply,Set.mem_ofPred_eq]
  · filter_upwards [regular_ae g.1] with ω hω
    rw [drop_labels]
    exact iff_of_eq (congrArg (· = x) (window_labels (d:=0) (L:=K+1) (m:=-1) hω (by omega)
      (by push_cast; omega) (B ω) hst))

end TetrominoDeposition.Mix
