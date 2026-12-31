/-
Le Chen. P:sh-chord A4a. Replacements and translations of marked anchors. A3 supplies both
comparisons and the measure-preserving slide on the complete film. Book, Chapters 14 and 20.
-/
module

public import TetrominoDeposition.Sh.Chord.MedianIteration.Median.Changes
public import TetrominoDeposition.Sh.MarkReplace.Law
public import TetrominoDeposition.Sh.MarkReplace.Model

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Sh.Link.Median

open Graphical Cell Cell.Chord

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure Ω'} [IsProbabilityMeasure Q]
  {N : Ω → Counts} {M : Ω → Marks} {μ : Measure Mark}
  {T s d l : Time} {i j : ℕ} {k : ℤ} {b : Bool}
  {w D q r m z A R π : ℝ}

lemma pullInputs (h : Inputs μ P N M) {q : Ω' → Ω} (hq : MeasurePreserving q Q P) :
    Inputs μ Q (N ∘ q) (M ∘ q) := by
  obtain ⟨⟨mn,hp,hi,hj,hl⟩,mb,hb,hu,hv⟩ := h
  refine ⟨⟨mn.comp hq.measurable,hq.quasiMeasurePreserving.ae hp,
    pull_indep hq (fun _ => mn.eval) hi,?_,?_⟩,mb.comp hq.measurable,?_,
    pull_indep hq (fun _ => mb.eval) hu,fun i => (hv i).comp hq.hasLaw⟩
  · intro i k d hd
    exact pull_indep hq (fun _ => mn.eval.eval.sub mn.eval.eval) (hj i k d hd)
  · exact fun i s t hst => (hl i s t hst).comp hq.hasLaw
  · apply (indepFun_iff_map_prod_eq_prod_map_map (mn.comp hq.measurable).aemeasurable
      (mb.comp hq.measurable).aemeasurable).mpr
    change Q.map ((fun ω => (N ω,M ω)) ∘ q) = _
    rw [← Measure.map_map (mn.prodMk mb) hq.measurable,← Measure.map_map mn hq.measurable,
      ← Measure.map_map mb hq.measurable,hq.map_eq]
    exact hb.map_prod_eq_prod_map_map mn.aemeasurable mb.aemeasurable

/-- Translating an interval preserves both exterior reads, even at the two ends of the grid. -/
lemma exterior (t s T : Time) (k : ℤ) (f : MarkReplace.Film) :
    clipRecord 0 t (MarkReplace.tape f) = clipRecord 0 t (MarkReplace.tape (MarkReplace.slide t s k f)) ∧
    clipRecord (t+s) (T-(t+s)) (MarkReplace.tape f) =
      clipRecord (t+s) (T-(t+s)) (MarkReplace.tape (MarkReplace.slide t s k f)) := by
  simp only [← MarkReplace.excerpt_eq,MarkReplace.excerpt,MarkReplace.late_zero,
    MarkReplace.slide_early,MarkReplace.slide_late,and_self]

lemma slideCopy (hc : Inputs μ P N M) (t s T : Time) (k : ℤ) :
    let D := fun ω => (N ω,M ω)
    ∃ (N' : Ω → Counts) (M' : Ω → Marks), Inputs μ P N' M' ∧
      let D' := fun ω => (N' ω,M' ω)
      (∀ᵐ ω ∂P, clipRecord 0 t (D ω) = clipRecord 0 t (D' ω) ∧
        clipRecord (t+s) (T-(t+s)) (D ω) = clipRecord (t+s) (T-(t+s)) (D' ω)) ∧
        (∀ᵐ ω ∂P, D' ω = slideRecord t s k (D ω)) := by
  intro D
  obtain ⟨ρ,hρ,hr,J,hj,hj'⟩ := MarkReplace.build_model hc
  have h := pullInputs hr ((MarkReplace.slide_mp hr t s k).comp hj)
  refine ⟨_,_,h,?_⟩
  intro D'
  have he (ω : Ω) : D' ω = MarkReplace.tape (MarkReplace.slide t s k (J ω)) := rfl
  constructor
  · filter_upwards [hj'] with ω hw
    change MarkReplace.tape (J ω) = D ω at hw
    rw [he,← hw]
    exact exterior t s T k (J ω)
  filter_upwards [hj'] with ω hw
  change MarkReplace.tape (J ω) = D ω at hw
  rw [he,← hw,MarkReplace.slide_eq]

variable {N' : Ω → Counts} {M' : Ω → Marks}

lemma recordLaw (hc : Inputs μ P N M) (hc' : Inputs μ P N' M')
    (T : Time) (w : ℝ) :
    IdentDistrib (recordScore T w ∘ fun ω => (N' ω,M' ω))
      (recordScore T w ∘ fun ω => (N ω,M ω)) P P := by
  obtain ⟨ρ,hρ,hr,_⟩ := MarkReplace.build_model hc
  exact (MarkReplace.gain_equiv hc' hr T w 0).trans (MarkReplace.gain_equiv hc hr T w 0).symm

def replacement (μ : Measure Mark) (P : Measure Ω) (N : Ω → Counts) (M : Ω → Marks)
    (T : Time) (w D A R π : ℝ) (Y : Time → ℝ) :=
  let U := fun ω => (N ω,M ω)
  let F := recordScore T w ∘ U
  ∀ s : Time, (T:ℝ)/R ≤ (s:ℝ) → ∀ i j : ℕ, i < j → (j:Time)*s = T →
    let t := (i:Time)*s
    ∀ (N' : Ω → Counts) (M' : Ω → Marks), Inputs μ P N' M' →
      let U' := fun ω => (N' ω,M' ω)
      (∀ᵐ ω ∂P, clipRecord 0 t (U ω) = clipRecord 0 t (U' ω) ∧
        clipRecord (t+s) (T-(t+s)) (U ω) = clipRecord (t+s) (T-(t+s)) (U' ω)) →
      P.real {ω | D*A*Y s < |F ω-recordScore T w (U' ω)|} ≤ R^(-(11000:ℝ))*π

def translation (P : Measure Ω) (N : Ω → Counts) (M : Ω → Marks)
    (T : Time) (w D A R π : ℝ) (Y W : Time → ℝ) :=
  let U := fun ω => (N ω,M ω)
  let F := recordScore T w ∘ U
  ∀ t s l d : Time, t+s ≤ T → (T:ℝ)/R ≤ (l:ℝ) →
    (l:ℝ)*A^2000 ≤ (T:ℝ) → (d:ℝ) = (l:ℝ)*A^800 →
    ∀ k : ℤ, |(k:ℝ)| ≤ A^300*(⌈W l⌉₊:ℝ) →
      let G := recordScore T w ∘ slideRecord t s k ∘ U
      let Q := P.prod (P.prod P)
      IdentDistrib G F P P ∧
        ∃ F' : Ω × Ω × Ω → ℝ, IdentDistrib F' F Q P ∧
          Q.real {ω | F' ω+D*A*Y d < max (F ω.1) (G ω.1)} ≤ R^(-(10500:ℝ))*π

variable {Y₀ W₀ : Time → ℝ}

lemma slideTail (hc : Inputs μ P N M)
    (hp : replacement μ P N M T w D A R π Y₀)
    (hs : (T:ℝ)/R ≤ (s:ℝ)) (hi : i < j) (hj : (j:Time)*s = T) (k : ℤ) :
    let U := fun ω => (N ω,M ω)
    let F := recordScore T w ∘ U
    let G := recordScore T w ∘ slideRecord ((i:Time)*s) s k ∘ U
    P.real {ω | D*A*Y₀ s < |F ω-G ω|} ≤ R^(-(11000:ℝ))*π := by
  intro U F G
  obtain ⟨N',M',hc',hh,he⟩ := slideCopy hc ((i:Time)*s) s T k
  have hu := hp s hs i j hi hj N' M' hc' hh
  refine le_trans (le_of_eq (measureReal_congr ?_)) hu
  filter_upwards [he] with ω hw
  change D*A*Y₀ s < |F ω-recordScore T w (slideRecord ((i:Time)*s) s k (U ω))| ↔
    D*A*Y₀ s < |F ω-recordScore T w (N' ω,M' ω)|
  rw [hw]

/-- One level, with the two comparisons at the actual tilt. -/
structure Comparisons (μ : Measure Mark) (P : Measure Ω) (N : Ω → Counts)
    (M : Ω → Marks) (T : Time) (w D A R : ℝ) (b : Bool) (m z q r : ℝ)
    (Y W : Time → ℝ) : Prop where
  clocks : Inputs μ P N M
  cost : 1 ≤ D
  absorbs : D ≤ A
  base_le : A ≤ R
  scales : RampScales T R Y
  selected : Chosen P (recordScore T w ∘ fun ω => (N ω,M ω)) b m z q r (Y T)
  piece : replacement μ P N M T w D A R (r^(-q)) Y
  shift : translation P N M T w D A R (r^(-q)) Y W

lemma Comparisons.changed (h : Comparisons μ P N M T w D A R b m z q r Y₀ W₀) :
    let U := fun ω => (N ω,M ω)
    let F := recordScore T w ∘ U
    let Φ := rampTail b m z q
    ∀ s : Time, (T:ℝ)/R ≤ (s:ℝ) → ∀ i j : ℕ, i < j → (j:Time)*s = T →
      let t := (i:Time)*s
      ∀ (N' : Ω → Counts) (M' : Ω → Marks), Inputs μ P N' M' →
        let U' := fun ω => (N' ω,M' ω)
        let F' := recordScore T w ∘ U'
        (∀ᵐ ω ∂P, clipRecord 0 t (U ω) = clipRecord 0 t (U' ω) ∧
          clipRecord (t+s) (T-(t+s)) (U ω) = clipRecord (t+s) (T-(t+s)) (U' ω)) →
        changeRamp P F (Φ ∘ F) F' (Φ ∘ F') (A^2*Y₀ s) R (r^(-q)) (rampCost D) (Y₀ T) := by
  intro U F Φ s hs i j hi hj t N' M' hc' U' F' he
  have ha := h.cost.trans h.absorbs
  have hr := ha.trans h.base_le
  obtain ⟨hy,ht,_⟩ := h.scales.piece s hs (grid_duration hi hj).1
  have hz := ht.trans (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hy.le
    (one_le_pow₀ (n:=2) ha)) (zero_le_one.trans hr))
  exact h.selected.change (recordLaw h.clocks hc' T w) hr hz h.cost
    (raised_cap (F:=F) (U:=F') hr h.selected.price ha h.absorbs hy
      (h.piece s hs i j hi hj N' M' hc' he))

lemma Comparisons.moved (h : Comparisons μ P N M T w D A R b m z q r Y₀ W₀)
    (hl : (T:ℝ)/R ≤ (l:ℝ)) (hs : (s:ℝ) = (l:ℝ)*A^2000)
    (hd : (d:ℝ) = (l:ℝ)*A^800) (hj : 0 < j) (ht : (j:Time)*s = T)
    (hk : |(k:ℝ)| ≤ A^300*(⌈W₀ l⌉₊:ℝ)) :
    let U := fun ω => (N ω,M ω)
    let Φ := rampTail b m z q
    let G := Φ ∘ recordScore T w ∘ U
    let L := fun i : ℕ => Φ ∘ recordScore T w ∘ slideRecord ((i:Time)*s) s k ∘ U
    shiftRamp P G L j A (r^(-q)) (rampCost D) (Y₀ T) (Y₀ d) := by
  intro U Φ G L
  have ha := h.cost.trans h.absorbs
  have hr := ha.trans h.base_le
  obtain ⟨h₁,h₂,h₃⟩ := scale_lengths ha hs hd
  have hs' := (grid_duration hj ht).1
  have hd' := h₂.trans hs'
  have hu := hl.trans h₁
  have hv := hu.trans (show (d:ℝ) ≤ s by exact_mod_cast h₂)
  have hj' := parents_le h.scales.time hr hv ht
  have hy := (h.scales.piece s hv hs').1
  obtain ⟨hw,hw',_⟩ := h.scales.piece d hu hd'
  have he := parent_product h.scales ha hv hu hs' hd' h₃ ht
  refine shift_total h.cost ha h.base_le hj' h.selected.price hy hw he ?_
  intro i hi
  have h₄ : (l:ℝ)*A^2000 ≤ (T:ℝ) := hs.symm.trans_le (by exact_mod_cast hs')
  obtain ⟨hg,hg'⟩ := h.shift ((i:Time)*s) s l d (grid_duration hi ht).2 hl h₄ hd k hk
  have h₅ := firstChange h.selected hg hr h.cost ha hw hw' hg'
  have h₆ := slideTail h.clocks h.piece hv hi ht k
  exact ⟨h₅.1,h₅.2,secondChange h.selected hg hr ha h.absorbs hy h₆ h₅.2⟩

end TetrominoDeposition.Sh.Link.Median
