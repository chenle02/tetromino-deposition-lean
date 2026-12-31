/- Le Chen. T:sh-order. -/
module

public import TetrominoDeposition.Sh.AnchorReachProof
public import TetrominoDeposition.Sh.AnchorMomentsProof
public import TetrominoDeposition.Cell.OppositeEnd

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Sh.Anchor

open Graphical Cell

variable {n : Counts} {ρ u v : ℝ} {w : Window} {x y z i : ℤ} {side : EndFixed}
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {N : Ω → Counts}

/-! ### Two adjacent windows, seen from the fixed end -/

/-- The start of the window of length a at the fixed end, and of the window of length b beyond. -/
def nearStart (side : EndFixed) (b : Time) : Time :=
  match side with
  | .output => b
  | .input => 0

def farStart (side : EndFixed) (a : Time) : Time :=
  match side with
  | .output => 0
  | .input => a

def near (side : EndFixed) (a b : Time) : Window := moveWindow (nearStart side b) (initialWindow a)
def far (side : EndFixed) (a b : Time) : Window := moveWindow (farStart side a) (initialWindow b)

lemma join_fan (hρ : ρ ∈ Icc (0 : ℝ) 1) (hn : good n) (a b : Time) {i j : ℤ}
    (h₁ : 0 ≤ fan ρ n (near side a b) z side i)
    (h₂ : 0 ≤ fan ρ n (far side a b) (z+i) side j) :
    fan ρ n (near side a b) z side i + fan ρ n (far side a b) (z+i) side j ≤
      fan ρ n (initialWindow (a+b)) z side (i+j) := by
  have e {p q r s : Time} (hp : p = r) (hq : q = s) {h : p ≤ q} {h' : r ≤ s} :
      (⟨(p,q),h⟩ : Window) = ⟨(r,s),h'⟩ := Subtype.ext (Prod.ext hp hq)
  cases side with
  | output =>
    have w₁ : near .output a b = ⟨(b,a+b),le_add_self⟩ := e (add_zero b) (add_comm b a)
    have w₂ : far .output a b = ⟨(0,b),bot_le⟩ := e (add_zero 0) (zero_add b)
    rw [w₁] at h₁ ⊢
    rw [w₂] at h₂ ⊢
    have := pair_join (x:=z+i+j) (y:=z) (z:=z+i) hρ hn bot_le le_add_self h₂ h₁
    rw [add_comm]
    simp only [fan,EndFixed.start,EndFixed.finish,initialWindow,add_assoc] at this ⊢
    exact this
  | input =>
    have w₁ : near .input a b = ⟨(0,a),bot_le⟩ := e (add_zero 0) (zero_add a)
    have w₂ : far .input a b = ⟨(a,a+b),le_self_add⟩ := e (add_zero a) rfl
    rw [w₁] at h₁ ⊢
    rw [w₂] at h₂ ⊢
    have := pair_join (x:=z) (y:=z+i+j) (z:=z+i) hρ hn bot_le le_self_add h₁ h₂
    simp only [fan,EndFixed.start,EndFixed.finish,initialWindow,add_assoc] at this ⊢
    exact this

/-- The best near path followed by the best far path. -/
lemma join_score (hρ : ρ ∈ Icc (0 : ℝ) 1) (hn : good n) (he : exactDepth n) (a b : Time)
    (h : 0 ≤ fan ρ n (near side a b) z side i) :
    fan ρ n (near side a b) z side i + slope side u * i +
        score ρ n full (z+i) (far side a b) side u ≤
      score ρ n full z (initialWindow (a+b)) side u := by
  obtain ⟨j,hj,e⟩ := (score_attained (z:=z+i) (w:=far side a b) (side:=side) (u:=u) hρ hn he).1
  have hb := join_fan hρ hn a b h hj
  have ht := ((score_attained (z:=z) (w:=initialWindow (a+b)) (side:=side) (u:=u) hρ hn he).2
    (i+j) ((add_nonneg h hj).trans hb)).1
  rw [e]
  push_cast at ht
  linarith

/-! ### Equal laws of single scores and values -/

lemma start_window (t : Time) : moveWindow 0 (initialWindow t) = initialWindow t :=
  Subtype.ext (Prod.ext (add_zero 0) (zero_add t))

lemma score_move (hρ : ρ ∈ Ioc (0 : ℝ) 1) (h : Clocks P N) (z : ℤ) (c a : Time)
    (side : EndFixed) (u : ℝ) :
    IdentDistrib (fun ω => score ρ (N ω) full z (moveWindow c (initialWindow a)) side u)
      (fun ω => score ρ (N ω) full 0 (initialWindow a) side u) P P := by
  obtain ⟨hs,ht,-,-⟩ := anchorLaws ρ hρ _ P N h
  have m (z : ℤ) : Measurable fun X : AnchorField => (X z (initialWindow a)).2 side u :=
    measurable_id.eval.eval.snd.eval.eval
  have h₁ := (ht c).comp (m z)
  have h₂ := (hs z).comp (m 0)
  refine h₁.trans ?_
  simpa only [comp_def,shift,zero_add,anchorField] using h₂

/-- For one pair of sites the two ends give one law. The offset changes its sign. -/
lemma fan_swap (hρ : ρ ∈ Ioc (0 : ℝ) 1) (h : Clocks P N) (w : Window) (side : EndFixed) (i : ℤ) :
    IdentDistrib (fun ω => fan ρ (N ω) w 0 side i)
      (fun ω => fan ρ (N ω) w 0 (opposite side) (-i)) P P := by
  have hs := (anchorLaws ρ hρ _ P N h).1
  have m : Measurable fun X : AnchorField => (X 0 w).1 i := measurable_id.eval.eval.fst.eval
  have m' : Measurable fun X : AnchorField => (X 0 w).1 (-i) := measurable_id.eval.eval.fst.eval
  cases side with
  | output =>
    have := ((hs (-i)).comp m).symm
    simpa only [comp_def,shift,anchorField,fan,opposite,EndFixed.start,EndFixed.finish,
      zero_add,neg_add_cancel] using this
  | input =>
    have := (hs i).comp m'
    simpa only [comp_def,shift,anchorField,fan,opposite,EndFixed.start,EndFixed.finish,
      zero_add,add_neg_cancel] using this

/-! ### Independence of the two windows -/

omit [IsProbabilityMeasure P] in
/-- The sum over the choice of the near leg. The choice is measurable in X. -/
lemma split_choice {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {X : Ω → α} {Y : Ω → β}
    (hX : Measurable X) (hY : Measurable Y) (hi : IndepFun X Y P) {A : ℤ → Set α}
    (hA : ∀ i, MeasurableSet (A i)) (hc : ∀ᵐ ω ∂P, ∃ i, X ω ∈ A i)
    {K : α → ℝ≥0∞} (hK : Measurable K) {V : ℤ → β → ℝ≥0∞} (hV : ∀ i, Measurable (V i)) :
    ∃ E : ℕ → Set Ω, (∀ k, MeasurableSet (E k)) ∧ Pairwise (Disjoint on E) ∧
      (∀ᵐ ω ∂P, ω ∈ ⋃ k, E k) ∧
      ∀ k, ∃ i, (∀ ω ∈ E k, X ω ∈ A i) ∧ ∫⁻ ω in E k, K (X ω) * V i (Y ω) ∂P =
        (∫⁻ ω in E k, K (X ω) ∂P) * ∫⁻ ω, V i (Y ω) ∂P := by
  let e : ℕ ≃ ℤ := Equiv.intEquivNat.symm
  let D := disjointed fun k => A (e k)
  have hD (k : ℕ) : MeasurableSet (D k) := MeasurableSet.disjointed (fun k => hA (e k)) k
  have hsub (k : ℕ) : D k ⊆ A (e k) := disjointed_subset _ k
  refine ⟨fun k => X ⁻¹' D k,fun k => hX (hD k),fun j k h => ?_,?_,
    fun k => ⟨e k,fun ω h => hsub k h,?_⟩⟩
  · exact (disjoint_disjointed _ h).preimage X
  · filter_upwards [hc] with ω ⟨i,hi⟩
    rw [← preimage_iUnion,mem_preimage,iUnion_disjointed]
    exact mem_iUnion.mpr ⟨e.symm i,by simpa using hi⟩
  · have hm : Measurable ((D k).indicator K) := hK.indicator (hD k)
    have hp := lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun
      (hm.comp hX) ((hV (e k)).comp hY) (hi.comp hm (hV (e k)))
    rw [← lintegral_indicator (hX (hD k)),← lintegral_indicator (hX (hD k))]
    refine Eq.trans (lintegral_congr fun ω => ?_) (hp.trans ?_)
    · by_cases h : X ω ∈ D k <;> simp [indicator,h]
    · congr 1

omit [IsProbabilityMeasure P] in
/-- A product bound for each choice of the near leg. -/
lemma choice_mul {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {X : Ω → α} {Y : Ω → β}
    (hX : Measurable X) (hY : Measurable Y) (hi : IndepFun X Y P) {A : ℤ → Set α}
    (hA : ∀ i, MeasurableSet (A i)) (hc : ∀ᵐ ω ∂P, ∃ i, X ω ∈ A i)
    {K : α → ℝ≥0∞} (hK : Measurable K) {V : ℤ → β → ℝ≥0∞} (hV : ∀ i, Measurable (V i))
    {c : ℝ≥0∞} (hc' : ∀ i, ∫⁻ ω, V i (Y ω) ∂P ≤ c) {W : Ω → ℝ≥0∞}
    (hW : ∀ᵐ ω ∂P, ∀ i, X ω ∈ A i → W ω ≤ K (X ω) * V i (Y ω)) :
    ∫⁻ ω, W ω ∂P ≤ (∫⁻ ω, K (X ω) ∂P) * c := by
  obtain ⟨E,hE,hd,hu,hs⟩ := split_choice hX hY hi hA hc hK hV
  have full' (f : Ω → ℝ≥0∞) : ∫⁻ ω, f ω ∂P = ∑' k, ∫⁻ ω in E k, f ω ∂P := by
    rw [← lintegral_iUnion hE hd,Measure.restrict_eq_self_of_ae_mem hu]
  rw [full' W,full' (fun ω => K (X ω)),← ENNReal.tsum_mul_right]
  refine tsum_le_tsum fun k => ?_
  obtain ⟨i,hi,e⟩ := hs k
  refine le_trans ?_ (e.trans_le (by gcongr; exact hc' i))
  refine lintegral_mono_ae ((ae_restrict_iff' (hE k)).mpr ?_)
  filter_upwards [hW] with ω h hω
  exact h i (hi ω hω)

/-- A lower bound by a sum for each choice of the near leg. -/
lemma choice_add {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {X : Ω → α} {Y : Ω → β}
    (hX : Measurable X) (hY : Measurable Y) (hi : IndepFun X Y P) {A : ℤ → Set α}
    (hA : ∀ i, MeasurableSet (A i)) (hc : ∀ᵐ ω ∂P, ∃ i, X ω ∈ A i)
    {K : α → ℝ≥0∞} (hK : Measurable K) {V : ℤ → β → ℝ≥0∞} (hV : ∀ i, Measurable (V i))
    {c : ℝ≥0∞} (hc' : ∀ i, ∫⁻ ω, V i (Y ω) ∂P = c) {W : Ω → ℝ≥0∞}
    (hW : ∀ᵐ ω ∂P, ∀ i, X ω ∈ A i → K (X ω) + V i (Y ω) ≤ W ω) :
    (∫⁻ ω, K (X ω) ∂P) + c ≤ ∫⁻ ω, W ω ∂P := by
  obtain ⟨E,hE,hd,hu,hs⟩ := split_choice hX hY hi hA hc (K := fun _ => 1) measurable_const hV
  have full' (f : Ω → ℝ≥0∞) : ∫⁻ ω, f ω ∂P = ∑' k, ∫⁻ ω in E k, f ω ∂P := by
    rw [← lintegral_iUnion hE hd,Measure.restrict_eq_self_of_ae_mem hu]
  have hone : c = ∑' k, (∫⁻ _ in E k, 1 ∂P) * c := by
    rw [ENNReal.tsum_mul_right,← full' (fun _ => 1),lintegral_one,measure_univ,one_mul]
  rw [full' W,full' (fun ω => K (X ω)),hone,← tsum_add]
  refine tsum_le_tsum fun k => ?_
  obtain ⟨i,hi,e⟩ := hs k
  rw [hc' i] at e
  rw [← e,← lintegral_add_left (f := fun ω => K (X ω)) (hK.comp hX)]
  refine lintegral_mono_ae ((ae_restrict_iff' (hE k)).mpr ?_)
  filter_upwards [hW] with ω h hω
  simpa only [one_mul] using h i (hi ω hω)

/-- The near and far windows read independent counts X and Y. -/
lemma legs (hρ : ρ ∈ Ioc (0 : ℝ) 1) (h : Clocks P N) (side : EndFixed) (a b : Time) :
    ∃ (X Y : Ω → Counts) (w₁ w₂ : Window), Measurable X ∧ Measurable Y ∧ IndepFun X Y P ∧
      ((∀ᵐ ω ∂P, ∀ z, readField ρ (X ω) z w₁ = anchorField ρ (N ω) z (near side a b)) ∧
        ∀ᵐ ω ∂P, ∀ x y, pairRead ρ w₁ (X ω) x y = pairValue ρ (N ω) (near side a b) x y) ∧
      (∀ᵐ ω ∂P, ∀ z, readField ρ (Y ω) z w₂ = anchorField ρ (N ω) z (far side a b)) ∧
        ∀ᵐ ω ∂P, ∀ x y, pairRead ρ w₂ (Y ω) x y = pairValue ρ (N ω) (far side a b) x y := by
  have hρ' := unit_mem hρ
  have ev := search_event h
  have hc (t : Time) : Measurable fun ω => cutCounts t (N ω) := (cutCounts_meas t).comp h.1
  have he (t : Time) : Measurable fun ω => elapsed t (N ω) := (elapsed_meas t).comp h.1
  have late (c t : Time) : (∀ᵐ ω ∂P, ∀ z, readField ρ (elapsed c (N ω)) z (initialWindow t) =
      anchorField ρ (N ω) z (moveWindow c (initialWindow t))) ∧
      ∀ᵐ ω ∂P, ∀ x y, pairRead ρ (initialWindow t) (elapsed c (N ω)) x y =
        pairValue ρ (N ω) (moveWindow c (initialWindow t)) x y :=
    ⟨ev.mono fun ω e z => readField_elapsed hρ' e.1 e.2 c,ev.mono fun ω e x y => by
      rw [pairRead_eq hρ' (elapsed_good e.1 c),pair_elapsed e.1]⟩
  have early (t : Time) : (∀ᵐ ω ∂P, ∀ z, readField ρ (cutCounts t (N ω)) z (initialWindow t) =
      anchorField ρ (N ω) z (moveWindow 0 (initialWindow t))) ∧
      ∀ᵐ ω ∂P, ∀ x y, pairRead ρ (initialWindow t) (cutCounts t (N ω)) x y =
        pairValue ρ (N ω) (moveWindow 0 (initialWindow t)) x y := by
    rw [start_window]
    exact ⟨ev.mono fun ω e z => (readField_cut le_rfl).trans
      (congrFun (congrFun (readField_eq hρ' e.1 e.2) z) _),ev.mono fun ω e x y =>
      (pairRead_cut le_rfl).trans (pairRead_eq hρ' e.1)⟩
  cases side with
  | output =>
    exact ⟨_,_,_,_,he b,hc b,(cut_same h b).1.symm,late b a,early b⟩
  | input =>
    exact ⟨_,_,_,_,hc a,he a,(cut_same h a).1,early a,late a b⟩

/-- The offsets that give the score of the near window, read from the counts. -/
def winning (ρ : ℝ) (side : EndFixed) (z : ℤ) (u : ℝ) (w : Window) (i : ℤ) : Set Counts :=
  {c | 0 ≤ pairRead ρ w c (side.start z i) (side.finish z i) ∧ (readField ρ c z w).2 side u =
    pairRead ρ w c (side.start z i) (side.finish z i) + slope side u * i}

lemma score_meas (ρ : ℝ) (side : EndFixed) (z : ℤ) (u : ℝ) (w : Window) :
    Measurable fun c => (readField ρ c z w).2 side u :=
  (readField_meas ρ).eval.eval.snd.eval.eval

lemma winning_meas (ρ : ℝ) (side : EndFixed) (z : ℤ) (u : ℝ) (w : Window) (i : ℤ) :
    MeasurableSet (winning ρ side z u w i) :=
  (measurableSet_le measurable_const (pairRead_meas ρ w _ _)).inter
    (measurableSet_eq_fun (score_meas ρ side z u w) ((pairRead_meas ρ w _ _).add_const _))

/-- The scores of the near and far windows. X carries the near window. -/
lemma two_legs (hρ : ρ ∈ Ioc (0 : ℝ) 1) (h : Clocks P N) (side : EndFixed) (z : ℤ) (u : ℝ)
    (a b : Time) : ∃ (X Y : Ω → Counts) (A : ℤ → Set Counts) (F : Counts → ℝ)
      (G : ℤ → Counts → ℝ), Measurable X ∧ Measurable Y ∧ IndepFun X Y P ∧
      (∀ i, MeasurableSet (A i)) ∧ Measurable F ∧ (∀ i, Measurable (G i)) ∧
      (∀ᵐ ω ∂P, ∃ i, X ω ∈ A i) ∧
      (∀ᵐ ω ∂P, ∀ i, X ω ∈ A i →
        F (X ω) + G i (Y ω) ≤ score ρ (N ω) full z (initialWindow (a+b)) side u) ∧
      IdentDistrib (fun ω => F (X ω))
        (fun ω => score ρ (N ω) full 0 (initialWindow a) side u) P P ∧
      ∀ i, IdentDistrib (fun ω => G i (Y ω))
        (fun ω => score ρ (N ω) full 0 (initialWindow b) side u) P P := by
  have hρ' := unit_mem hρ
  have ev := search_event h
  obtain ⟨X,Y,w₁,w₂,hX,hY,hi,⟨e₁,p₁⟩,e₂,-⟩ := legs hρ h side a b
  let F := fun c => (readField ρ c z w₁).2 side u
  let G := fun (i : ℤ) c => (readField ρ c (z+i) w₂).2 side u
  have eF : (fun ω => F (X ω)) =ᵐ[P] fun ω => score ρ (N ω) full z (near side a b) side u :=
    e₁.mono fun ω e => congrArg (fun p => p.2 side u) (e z)
  have eG (i : ℤ) : (fun ω => G i (Y ω)) =ᵐ[P]
      fun ω => score ρ (N ω) full (z+i) (far side a b) side u :=
    e₂.mono fun ω e => congrArg (fun p => p.2 side u) (e (z+i))
  refine ⟨X,Y,winning ρ side z u w₁,F,G,hX,hY,hi,winning_meas ρ side z u w₁,
    score_meas ρ side z u w₁,fun i => score_meas ρ side (z+i) u w₂,?_,?_,?_,fun i => ?_⟩
  · filter_upwards [ev,eF,p₁] with ω e h₁ h₂
    obtain ⟨i,hi,hs⟩ := (score_attained (z:=z) (w:=near side a b) (side:=side) (u:=u)
      hρ' e.1 e.2).1
    refine ⟨i,(h₂ _ _).symm ▸ hi,h₁.trans (hs.trans ?_)⟩
    rw [h₂]
    rfl
  · filter_upwards [ev,p₁,ae_all_iff.mpr eG] with ω e h₂ h₃ i ⟨hi,hs⟩
    rw [h₂] at hi hs
    rw [show F (X ω) = _ from hs,h₃ i]
    exact join_score hρ' e.1 e.2 a b hi
  · exact (IdentDistrib.of_ae_eq ((score_meas ρ side z u w₁).comp hX).aemeasurable eF).trans
      (score_move hρ h z _ a side u)
  · exact (IdentDistrib.of_ae_eq ((score_meas ρ side (z+i) u w₂).comp hY).aemeasurable
      (eG i)).trans (score_move hρ h (z+i) _ b side u)

end TetrominoDeposition.Sh.Anchor
