/-
Le Chen. The exterior model (row 4, unit 4D2): the closure. Part (1) from the merged record of
two copies (a marked line record, `merged_clocks`), the word identities of `Words` and the
measurable program of `Measure`; the law of the duplicated word from the splitting comparison
at θ = η = 0. Part (2) from the good exteriors of 4D and the word identities.
Book, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.ExteriorModel.Measure
public import TetrominoDeposition.Ring.Exterior.Closure
public import TetrominoDeposition.Ring.SplittingClosure
public import TetrominoDeposition.Ring.Lift.Common

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Function

namespace TetrominoDeposition.Ring

open Graphical Confined Lift Crossing Exterior TwoChances

namespace ExteriorModel

variable {L : ℕ} [NeZero L]

/-- A negative visit distance is no condition: replace it by zero. -/
lemma sight_max (I : List ℤ) (c d : ℝ) (x : ℤ) (zs : List ℤ) :
    sight (some (I, c, d)) x zs ↔ sight (some (I, c, max d 0)) x zs := by
  simp only [sight]
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · rintro ⟨z, hz, hd⟩
    by_cases h0 : 0 ≤ d
    · exact ⟨z, hz, by rwa [max_eq_left h0]⟩
    · exact ⟨x, List.mem_cons_self, by rw [max_eq_right (not_le.mp h0).le]; exact abs_nonneg _⟩
  · rintro ⟨z, hz, hd⟩
    exact ⟨z, hz, (le_max_left d 0).trans hd⟩

omit [NeZero L] in
/-- Every visit gives the win event of a permitted visit. -/
lemma visit_permitted (hL : 6 ≤ L) (α : unitInterval) (v : Option Visit) :
    ∃ v', permitted L (Cell.cellLaw α) ([] : List (Background (2*L))) v' ∧
      ∀ (f g : Surface (2*L)) (s : ℝ) (w : List (Letter (2*L))), wins v f g s w ↔ wins v' f g s w := by
  rcases v with _ | ⟨I, c, d⟩
  · exact ⟨none, .inl ⟨by omega, rfl⟩, fun _ _ _ _ => Iff.rfl⟩
  · refine ⟨some (I, c, max d 0), .inr ⟨by omega, cell_support α, by simp, ?_⟩, ?_⟩
    · intro I' c' d' h
      cases h
      exact le_max_right _ _
    · intro f g s w
      simp only [wins]
      exact exists_congr fun x => exists_congr fun p =>
        and_congr_right fun _ => and_congr_left fun _ => sight_max I c d x p.1

lemma paired_nil {n : Counts} (hn : regular n) (b : Cell.Bits) (r : Time) :
    pairedWord univ r [] n (fun _ => false) (rowsFor (2*L) false b) = doubled (word L n b r) := by
  rw [batch_eq, common_batch L hn]

/-- The law of the duplicated word is the same in any two marked line records. -/
lemma law_doubled (hL : 6 ≤ L) {α : unitInterval}
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N : Ω → Counts} {K : Ω → Cell.Bits} (hm : MarkedClocks α P N K)
    {Ω' : Type*} [MeasurableSpace Ω'] {Q : Measure Ω'} [IsProbabilityMeasure Q]
    {N' : Ω' → Counts} {K' : Ω' → Cell.Bits} (hm' : MarkedClocks α Q N' K')
    (h : ∀ (v : Option Visit) (f g : Surface (2*L)) (s : ℝ),
      permitted L (Cell.cellLaw α) ([] : List (Background (2*L))) v →
      P {ω | wins v f g s (pairedWord univ r [] (N ω) (fun _ => false) (rowsFor (2*L) false (K ω)))} ≤
        Q {ω | wins v f g s (pairedWord univ r [] (N' ω) (fun _ => false) (rowsFor (2*L) false (K' ω)))})
    (v : Option Visit) (f g : Surface (2*L)) (s : ℝ) :
    P {ω | wins v f g s (doubled (word L (N ω) (K ω) r))} ≤
      Q {ω | wins v f g s (doubled (word L (N' ω) (K' ω) r))} := by
  obtain ⟨v', hp, hv⟩ := visit_permitted hL α v
  have e1 : {ω | wins v f g s (doubled (word L (N ω) (K ω) r))} =ᵐ[P]
      {ω | wins v' f g s (pairedWord univ r [] (N ω) (fun _ => false) (rowsFor (2*L) false (K ω)))} := by
    refine Filter.eventuallyEqSet_iff.mpr ?_
    filter_upwards [regular_ae hm.1] with ω hω
    simp only [paired_nil hω, hv]
  have e2 : {ω | wins v f g s (doubled (word L (N' ω) (K' ω) r))} =ᵐ[Q]
      {ω | wins v' f g s (pairedWord univ r [] (N' ω) (fun _ => false) (rowsFor (2*L) false (K' ω)))} := by
    refine Filter.eventuallyEqSet_iff.mpr ?_
    filter_upwards [regular_ae hm'.1] with ω hω
    simp only [paired_nil hω, hv]
  rw [measure_congr e1, measure_congr e2]
  exact h v' f g s hp

lemma word_zero {n : Counts} (hn : regular n) (k : Cell.Bits) : word L n k 0 = [] := by
  have : total (sites L n) 0 = 0 := Finset.sum_eq_zero fun i _ => (hn _).1
  simp [word, this]

end ExteriorModel

open ExteriorModel

/-- 4D2 · ExteriorModel, proved. -/
theorem exteriorModelBound.{u} : ExteriorModelBound.{u} := by
  classical
  intro α hα
  obtain ⟨hex, hext⟩ := exteriorBound.{u} α hα
  refine ⟨hex, ?_, ?_⟩
  · -- part (1)
    intro Ω _ P _ N K hm X L _ hL r D pw
    have hm' := merged_clocks hm L
    have hreg := regular_ae hm.1
    have h1 := (measurePreserving_fst (μ := P) (ν := P)).quasiMeasurePreserving.ae hreg
    have h2 := (measurePreserving_snd (μ := P) (ν := P)).quasiMeasurePreserving.ae hreg
    have h3 := regular_ae hm'.1
    refine ⟨fun ω => launches_flags (L := L) r (N ω) (K ω), ?_, ?_, ?_⟩
    · filter_upwards [hreg] with ω hω
      exact launches_standing (L := L) hω r (K ω)
    · filter_upwards [h1, h2, h3] with q hq1 hq2 hq3
      exact ⟨hq3, fieldOf_merge L _ _ _ _, fun T hT => merged_part hq1 hq3 hT,
        merged_word hq1 hq2 hq3 r⟩
    · intro v f g s
      refine ⟨fun e => wins_null hm L r e v f g s, ?_⟩
      have hsplit : ∀ (v : Option Visit) (f g : Surface (2*L)) (s : ℝ) (θ : unitInterval)
          {S : Type u} [MeasurableSpace S] {P₁ : Measure S} [IsProbabilityMeasure P₁]
          {N₁ : S → Counts} {K₁ : S → Cell.Bits}, MarkedClocks α P₁ N₁ K₁ →
          ∀ {S' : Type u} [MeasurableSpace S'] {P₂ : Measure S'} [IsProbabilityMeasure P₂]
          {N₂ : S' → Counts} {K₂ : S' → Cell.Bits}, MarkedClocks α P₂ N₂ K₂ →
          permitted L (Cell.cellLaw α) ([] : List (Background (2*L))) v →
          P₁ {ω | wins v f g s (pairedWord univ r [] (N₁ ω) (fun _ => false)
              (rowsFor (2*L) false (K₁ ω)))} ≤
            P₂ {ω | wins v f g s (pairedWord univ r [] (N₂ ω) (fun _ => false)
              (rowsFor (2*L) false (K₂ ω)))} := by
        intro v f g s _ S _ P₁ _ N₁ K₁ hm₁ S' _ P₂ _ N₂ K₂ hm₂ hp
        have ho : fixedOutside (univ : Set (ZMod (2*L))) r [] := by simp [fixedOutside]
        exact (ringSplitting.{u}.2.2 L (Cell.cellLaw α) r univ [] ho v hp f g s _ _ le_rfl
          S P₁ N₁ _ _ (endpoint_inputs _ false hm₁)
          S' P₂ N₂ _ _ (endpoint_inputs _ false hm₂)).2.2
      have hle1 := law_doubled hL hm hm' (fun v f g s hp => hsplit v f g s 0 hm hm' hp) v f g s
      have hle2 := law_doubled hL hm' hm (fun v f g s hp => hsplit v f g s 0 hm' hm hp) v f g s
      have heq := le_antisymm hle2 hle1
      have e : {q : Ω × Ω | wins v f g s (pw false q)} =ᵐ[P.prod P]
          {q | wins v f g s (doubled (word L (mergeCounts L (N q.1) (N q.2))
            (mergeBits L (K q.1) (K q.2)) r))} := by
        refine Filter.eventuallyEqSet_iff.mpr ?_
        filter_upwards [h1, h2, h3] with q hq1 hq2 hq3
        simp only [pw, D, merged_word hq1 hq2 hq3 r]
      rw [measureReal_def, measureReal_def, measure_congr e, heq]
  · -- part (2)
    intro B t₀ a R A c hB hA hc δ t₁ p hδ hp Cj pj hCj hpj
    obtain ⟨M, K₀, C₀, S, hM, hK₀, hC₀, hSt₀, hSt₁, H⟩ :=
      hext B t₀ a R A c hB hA hc δ t₁ p hδ hp Cj pj hCj hpj
    refine ⟨M, K₀, C₀, S, hM, hK₀, hC₀, hSt₀, hSt₁, ?_⟩
    intro Ω _ P _ N K hm v hpen hsh hjn h hSh b L _ hL hCL m hm1 r pG D
    obtain ⟨G, -, hGm, -, hmass, hmeas, hgood⟩ := H Ω P N K hm hpen hsh hjn h hSh L hCL m hm1
    have hm' := merged_clocks hm L
    have hreg := regular_ae hm.1
    have h1 := (measurePreserving_fst (μ := P) (ν := P)).quasiMeasurePreserving.ae hreg
    have h2 := (measurePreserving_snd (μ := P) (ν := P)).quasiMeasurePreserving.ae hreg
    have h3 := regular_ae hm'.1
    have hq : ∀ᵐ q ∂(P.prod P), regular (N q.1) ∧ regular (N q.2) ∧
        regular (mergeCounts L (N q.1) (N q.2)) := by
      filter_upwards [h1, h2, h3] with q hq1 hq2 hq3
      exact ⟨hq1, hq2, hq3⟩
    have hqq := Measure.ae_ae_of_ae_prod hq
    set Bad := {ω' | ¬ (regular (N ω') ∧ ∀ᵐ ω ∂P, regular (N (ω', ω).1) ∧ regular (N (ω', ω).2) ∧
      regular (mergeCounts L (N (ω', ω).1) (N (ω', ω).2)))}
    have hBad : P Bad = 0 := by
      have := hreg.and hqq
      rwa [ae_iff] at this
    set Z := toMeasurable P Bad
    set G' := {ω' | pG / 2 ≤ P.real {ω | merge L (Cell.fieldOf (N ω') (K ω'))
      (Cell.fieldOf (N ω) (K ω)) ∈ G}}
    have hpG : 0 < pG := Real.exp_pos _
    refine ⟨G' \ Z, hmeas.diff (measurableSet_toMeasurable _ _), ?_, ?_⟩
    · rw [measureReal_def, measure_sdiff_null (by rw [measure_toMeasurable]; exact hBad)]
      exact hmass
    · rintro ω' ⟨hω'G, hω'Z⟩
      have hgω' : regular (N ω') ∧ ∀ᵐ ω ∂P, regular (N (ω', ω).1) ∧ regular (N (ω', ω).2) ∧
          regular (mergeCounts L (N (ω', ω).1) (N (ω', ω).2)) := by
        by_contra hc
        exact hω'Z (subset_toMeasurable P Bad hc)
      obtain ⟨hr', hae⟩ := hgω'
      have hA : pG / 2 ≤ P.real {ω | merge L (Cell.fieldOf (N ω') (K ω'))
          (Cell.fieldOf (N ω) (K ω)) ∈ G} := hω'G
      obtain ⟨hout, hcells, hpos⟩ := launches_standing (L := L) hr' r (K ω')
      refine ⟨hout, hcells, hpos, ?_, ?_⟩
      · -- (a)
        intro w hw hpart
        obtain ⟨ω, hωA, hωr⟩ : ∃ ω, merge L (Cell.fieldOf (N ω') (K ω'))
            (Cell.fieldOf (N ω) (K ω)) ∈ G ∧ (regular (N (ω', ω).1) ∧ regular (N (ω', ω).2) ∧
              regular (mergeCounts L (N (ω', ω).1) (N (ω', ω).2))) := by
          by_contra hne
          push Not at hne
          have hnull : P {ω | merge L (Cell.fieldOf (N ω') (K ω'))
              (Cell.fieldOf (N ω) (K ω)) ∈ G} = 0 := by
            refine measure_mono_null ?_ (ae_iff.mp hae)
            intro ω hω hc
            exact hne ω hω hc.1 hc.2.1 hc.2.2
          have : P.real {ω | merge L (Cell.fieldOf (N ω') (K ω'))
              (Cell.fieldOf (N ω) (K ω)) ∈ G} = 0 := by rw [measureReal_def, hnull]; rfl
          linarith
        obtain ⟨-, -, hr''⟩ := hωr
        have hF : Cell.fieldOf (mergeCounts L (N ω') (N ω)) (mergeBits L (K ω') (K ω)) ∈ G := by
          rw [fieldOf_merge]; exact hωA
        exact (hgood _ _ hr'' hF).2 w hw fun T hT => (hpart T hT).trans (merged_part hr' hr'' hT).symm
      · -- (b)
        refine hA.trans (real_mono_ae ?_)
        filter_upwards [hae] with ω hω hωA
        obtain ⟨-, hr2, hr''⟩ := hω
        have hF : Cell.fieldOf (mergeCounts L (N ω') (N ω)) (mergeBits L (K ω') (K ω)) ∈ G := by
          rw [fieldOf_merge]; exact hωA
        have hfull := (hgood _ _ hr'' hF).1
        intro x y q V ht
        have h0 : doubled (word L (mergeCounts L (N ω') (N ω)) (mergeBits L (K ω') (K ω)) 0) = [] := by
          rw [word_zero hr'']; rfl
        have hw := merged_word (k₁ := K ω') (k₂ := K ω) hr' hr2 hr'' r
        refine hfull x y q V ?_
        simp only [h0, List.length_nil, List.drop_zero]
        rw [hw]
        exact ht

end TetrominoDeposition.Ring
