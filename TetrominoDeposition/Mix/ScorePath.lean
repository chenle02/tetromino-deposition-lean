/-
Le Chen. One word of moves is a path with probability at most
the Poisson weight of its length times the fraction to the number of its side steps.
-/
module

public import TetrominoDeposition.Ages.KernelReader
public import TetrominoDeposition.Cell.StickyEvent

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Mix

open Graphical Cell Ages Ages.Diagram Ages.Diagram.Confined

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Bits} {α : unitInterval}
  {n : Counts} {b : Bits} {s t T : Time} {y : ℤ} {k : ℕ} {l : List ℤ} {w : Set Time}

/-- The letters of a word that change the site. -/
def sideSteps (l : List ℤ) : ℕ := l.countP (fun c => decide (c ≠ 0))

/-- The word l is the word of a path from the output y, on the window w. -/
def walks (n : Counts) (b : Bits) (s : Time) (y : ℤ) (w : Set Time) (l : List ℤ) : Prop :=
  ∃ x q, Route n (marks b) s y w l x q

/-- One step of a path: the latest ring at the site, its colour if the site changes,
and the rest of the word before it. -/
lemma walks_cons {c : ℤ} (h : walks n b s y w (c :: l)) :
    ∃ u ∈ w, ring n y u ∧ (∀ v ∈ w, ring n y v → v ≤ u) ∧
      (c = 0 ∨ b (y,leftLim (n y) u) = true) ∧ c ∈ ({-1,0,1} : Finset ℤ) ∧
      walks n b s (y+c) (Ioo s u) l := by
  obtain ⟨x,q,h⟩ := h
  cases h with
  | @step _ _ u a g _ _ _ _ hu fire hit last read tail =>
    obtain ⟨hj,hc⟩ := fits_launch (cell_fit b) fire hit read
    rw [Finset.mem_singleton] at hj
    obtain rfl : y = a := sub_eq_zero.mp hj
    refine ⟨u,hu,fire.1,fun v hv hr => last v hv (cover_iff.mpr hr),?_,hc,_,_,tail⟩
    have hr := read
    rw [← fire.2] at hr
    change c ∈ readers (cell (b (y,leftLim (n y) u))) at hr
    rw [(cell_data _).2.1] at hr
    cases hb : b (y,leftLim (n y) u)
    · left
      simpa [hb] using hr
    · exact Or.inr rfl

/-- The same word is a path when every launch is sticky. -/
lemma walks_all (h : walks n b s y w l) : walks n allSticky s y w l := by
  induction l generalizing y w with
  | nil =>
    obtain ⟨x,q,h⟩ := h
    cases h with
    | stop no => exact ⟨_,_,.stop fun u hu hc => no u hu (cover_iff.mpr (cover_iff.mp hc))⟩
  | cons c l ih =>
    obtain ⟨u,hu,hr,hm,-,hc,ht⟩ := walks_cons h
    obtain ⟨x,q,ht⟩ := ih ht
    refine ⟨x,_,.step (g := cell true) hu ⟨hr,rfl⟩ ?_ (fun v hv hv' => hm v hv (cover_iff.mp hv'))
      ?_ ht⟩
    · rw [(cell_data _).1, sub_self]; exact Finset.mem_singleton_self 0
    · rw [(cell_data _).2.1]; simpa using hc

/-- On fixed clocks a word reads as many different marks as it has side steps,
the same marks for every choice of the colours, and all of them are sticky. -/
lemma walks_marks (hn : regular n) (l : List ℤ) (y : ℤ) (w : Set Time)
    (he : ∃ b, walks n b s y w l) :
    ∃ K : Finset (ℤ × ℕ), K.card = sideSteps l ∧
      (∀ j ∈ K, ∃ v, (∃ v' ∈ w, v ≤ v') ∧ ring n j.1 v ∧ j.2 = leftLim (n j.1) v) ∧
      ∀ b, walks n b s y w l → ∀ j ∈ K, b j = true := by
  classical
  induction l generalizing y w with
  | nil => exact ⟨∅,by simp [sideSteps],by simp,by simp⟩
  | cons c l ih =>
    obtain ⟨b₀,h₀⟩ := he
    obtain ⟨u,hu,hr,hm,-,-,ht⟩ := walks_cons h₀
    obtain ⟨K,hK,hv,hb⟩ := ih (y+c) (Ioo s u) ⟨b₀,ht⟩
    have key : ∀ b, walks n b s y w (c :: l) →
        (c = 0 ∨ b (y,leftLim (n y) u) = true) ∧ ∀ j ∈ K, b j = true := by
      intro b h
      obtain ⟨u',hu',hr',hm',hc,-,ht'⟩ := walks_cons h
      obtain rfl : u' = u := le_antisymm (hm u' hu' hr') (hm' u hu hr)
      exact ⟨hc,hb b ht'⟩
    have hlt : ∀ j ∈ K, ∃ v, v < u ∧ ring n j.1 v ∧ j.2 = leftLim (n j.1) v := by
      intro j hj
      obtain ⟨v,⟨v',hv',hle⟩,h⟩ := hv j hj
      exact ⟨v,hle.trans_lt hv'.2,h⟩
    by_cases hc : c = 0
    · refine ⟨K,by simp [hK,sideSteps,hc],fun j hj => ?_,fun b h => (key b h).2⟩
      obtain ⟨v,hle,h⟩ := hlt j hj
      exact ⟨v,⟨u,hu,hle.le⟩,h⟩
    · have hnew : (y,leftLim (n y) u) ∉ K := by
        intro hj
        obtain ⟨v,hle,hg,h⟩ := hlt _ hj
        have hmono := (hn y).2.1
        exact absurd h (hg.2.trans_le (hmono.le_leftLim hle)).ne'
      refine ⟨insert (y,leftLim (n y) u) K,?_,fun j hj => ?_,fun b h j hj => ?_⟩
      · rw [Finset.card_insert_of_notMem hnew, hK]
        simp [sideSteps,hc]
      · rcases Finset.mem_insert.mp hj with rfl | hj
        · exact ⟨u,⟨u,hu,le_rfl⟩,hr,rfl⟩
        · obtain ⟨v,hle,h⟩ := hlt j hj
          exact ⟨v,⟨u,hu,hle.le⟩,h⟩
      · rcases Finset.mem_insert.mp hj with rfl | hj
        · exact (key b h).1.resolve_left hc
        · exact (key b h).2 j hj

omit [IsProbabilityMeasure P] in
/-- The probability that every mark of a finite set is sticky. -/
lemma marks_mass (h : MarkedClocks α P N B) (K : Finset (ℤ × ℕ)) :
    P {ω | ∀ j ∈ K, B ω j = true} = ENNReal.ofReal ((α : ℝ) ^ K.card) := by
  have he := iIndepFun_iff_measure_inter_preimage_eq_mul.mp h.2.2.2.1 K
    (sets := fun _ => {true}) (fun _ _ => measurableSet_singleton _)
  have hj (j : ℤ × ℕ) : P ((fun ω => B ω j) ⁻¹' {true}) = ENNReal.ofReal (α : ℝ) := by
    have hl := h.2.2.2.2 j
    rw [← Measure.map_apply_of_aemeasurable hl.aemeasurable (measurableSet_singleton _),
      hl.map_eq, bernoulliMeasure_apply_singleton_left _ (by decide)]
    rw [ENNReal.ofReal, Real.toNNReal_of_nonneg α.2.1]
    rfl
  simp only [hj, Finset.prod_const] at he
  rw [ENNReal.ofReal_pow α.2.1, ← he]
  congr 1
  ext ω
  simp

/-- The clocks with every launch sticky. -/
lemma sticky_clocks (h : MarkedClocks α P N B) : MarkedClocks 1 P N (fun _ => allSticky) := by
  refine ⟨h.1,measurable_const,indepFun_const_right _ _,?_,fun j => ?_⟩
  · rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro S A _
    by_cases hA : ∀ i ∈ S, true ∈ A i
    · rw [Finset.prod_congr rfl fun i hi => show P ((fun _ => allSticky i) ⁻¹' A i) = 1 by
        rw [show (fun _ : Ω => allSticky i) ⁻¹' A i = univ from
          preimage_const_of_mem (hA i hi), measure_univ], Finset.prod_const_one]
      rw [show (⋂ i ∈ S, (fun _ : Ω => allSticky i) ⁻¹' A i) = univ from
        eq_univ_of_forall fun ω => mem_iInter₂.mpr hA, measure_univ]
    · push Not at hA
      obtain ⟨i,hi,hA⟩ := hA
      have hz : (fun _ : Ω => allSticky i) ⁻¹' A i = ∅ := preimage_const_of_notMem hA
      rw [Finset.prod_eq_zero hi (by rw [hz, measure_empty])]
      exact measure_mono_null (biInter_subset_of_mem hi) (by rw [hz, measure_empty])
  · rw [bernoulliMeasure_one]
    exact hasLaw_dirac_iff.mpr (ae_of_all _ fun _ => rfl)

lemma stream_sticky (n : Counts) : stream true n allSticky = n := by
  funext i t
  simp [stream_repr, tally, Cell.pick, splitCount, hits, allSticky]

/-- With every launch sticky the event is a finished word of the library. -/
lemma walks_finished {Ω : Type*} {N : Ω → Counts} {B : Ω → Bits} {ω : Ω}
    (hn : regular (N ω)) (hl : l ∈ moveWords k) (h : walks (N ω) (B ω) s y (Ioc s t) l) :
    ω ∈ finished N (fun _ => allSticky) s t y k l := by
  obtain ⟨x,q,h⟩ := walks_all h
  refine (word_in_sticky hn allSticky hl y s t).mp ?_
  rw [← route_value h]
  change Route (stream true (N ω) allSticky) (marks allSticky) s y (Ioc s t) l x q
  rwa [stream_sticky]

/-- One word: Poisson weight of its length, times the fraction once per side step. -/
lemma walks_mass (h : MarkedClocks α P N B) (T : Time) (y : ℤ) (hl : l ∈ moveWords k) :
    P {ω | walks (N ω) (B ω) 0 y (Ioc 0 T) l} ≤
      ENNReal.ofReal ((poissonMeasure T).real {k} * (α : ℝ) ^ sideSteps l) := by
  let S : Set (Counts × Bits) := {p | ∃ x q : ℤ, word (cut 0 T p) T l y (Ioc 0 T) x q}
  have hS : MeasurableSet S := (cut_meas 0 T) (test_exists fun x => test_exists fun q =>
    word_meas T l x y q (fun _ => Ioc 0 T) fun i p => arrive_meas T i p measurableSet_Ioc)
  have hiff (n : Counts) (hn : regular n) (b : Bits) :
      (n,b) ∈ S ↔ walks n b 0 y (Ioc 0 T) l := by
    refine exists_congr fun x => exists_congr fun q => ?_
    have hw := word_iff (x := x) (k := q) hn (cut_tracks n b 0 T _) (confined_sum l y) Subset.rfl
      (moved_closed 0 0 T)
    simpa only [add_zero, zero_add] using hw
  let F := finished N (fun _ => allSticky) 0 T y k l
  have hF : MeasurableSet F := finished_meas (sticky_clocks h) _ _ _ _ _
  have hreg := regular_ae h.1
  have h1 : P {ω | walks (N ω) (B ω) 0 y (Ioc 0 T) l} = (P.map fun ω => (N ω,B ω)) S := by
    rw [Measure.map_apply (h.1.1.prodMk h.2.1) hS]
    refine measure_congr ?_
    filter_upwards [hreg] with ω hn
    exact (hiff (N ω) hn (B ω)).symm
  have hmN : IsProbabilityMeasure (P.map N) :=
    (Measure.isProbabilityMeasure_map_iff h.1.1.aemeasurable).mpr inferInstance
  have hmB : IsProbabilityMeasure (P.map B) :=
    (Measure.isProbabilityMeasure_map_iff h.2.1.aemeasurable).mpr inferInstance
  rw [h1, (indepFun_iff_map_prod_eq_prod_map_map h.1.1.aemeasurable h.2.1.aemeasurable).mp
    h.2.2.1, Measure.prod_apply hS, lintegral_map (measurable_measure_prodMk_left hS) h.1.1]
  have hle : ∀ᵐ ω ∂P, P.map B (Prod.mk (N ω) ⁻¹' S) ≤
      F.indicator (fun _ => ENNReal.ofReal ((α : ℝ) ^ sideSteps l)) ω := by
    filter_upwards [hreg] with ω hn
    by_cases he : ∃ b, walks (N ω) b 0 y (Ioc 0 T) l
    · have hin : ω ∈ F := by
        obtain ⟨b,hb⟩ := he
        exact walks_finished (B := fun _ => b) hn hl hb
      rw [indicator_of_mem hin]
      obtain ⟨K,hK,-,hb⟩ := walks_marks hn l y _ he
      rw [← hK, ← marks_mass h K, Measure.map_apply h.2.1 (measurable_prodMk_left hS)]
      exact measure_mono fun ω' hw => hb _ ((hiff _ hn _).mp hw)
    · have hz : Prod.mk (N ω) ⁻¹' S = ∅ :=
        eq_empty_of_forall_notMem fun b hb => he ⟨b,(hiff _ hn b).mp hb⟩
      rw [hz, measure_empty]
      exact bot_le
  refine (lintegral_mono_ae hle).trans ?_
  rw [lintegral_indicator hF, lintegral_const, Measure.restrict_apply_univ, mul_comm,
    ENNReal.ofReal_mul measureReal_nonneg]
  refine mul_le_mul_left (le_of_eq ?_) _
  have hm := finished_mass (sticky_clocks h) (show (0 : Time) ≤ T from bot_le) y k l
  have hf : fraction 1 * (T-0) = T := by
    rw [tsub_zero, show fraction 1 = 1 from rfl, one_mul]
  rw [hf] at hm
  rw [← hm, ofReal_measureReal]

end TetrominoDeposition.Mix
