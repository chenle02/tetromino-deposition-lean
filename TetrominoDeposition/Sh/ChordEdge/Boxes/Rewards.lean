/-
Le Chen. P:sh-chord B1. Comparing the positive reward of any box with the flat score. Book,
Chapter 20.
-/
module

public import TetrominoDeposition.Sh.ChordEdge.Boxes.Field
public import TetrominoDeposition.Sh.ChordEdge.Boxes.UnitNorm

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal

namespace TetrominoDeposition.Sh.ChordEdge.Boxes

open Graphical Cell

open Link.MarkReplace
open Edge (row rev maxSum listOf signedBall listConst)

variable {μ : Measure Mark} {Q : Measure Film} [IsProbabilityMeasure Q]
  {f : Film} {r T v M D C L c p σ ρ b ε η : ℝ} {k : ℕ} {t : Time} {x y z q : ℤ}

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {N : Ω → Counts} {B : Ω → Marks} {g : Ω → Film}

variable [IsProbabilityMeasure P] [IsProbabilityMeasure μ]

variable {m : ℕ} {a : ℝ} {F : ℤ → ℤ → ℝ}

lemma flat_upper {n : Counts} {d : Marks} (hn : good n) (hd : exactDepth n)
    (hq : passage n d 0 t x y = ↑q) :
    (q : ℝ) ≤ lineScore n d y (initialWindow t) .output 0 := by
  have he : leg n d 0 t x y 0 q := ⟨q,hq.ge,by simp⟩
  exact he.to_output (v:=initialWindow t) hn hd

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure P] in
lemma field_norm (hc : Inputs μ Q frames labels) (hg : MeasurePreserving g P Q)
    (he : ∀ᵐ ω ∂P, tape (g ω) = (N ω,B ω))
    (hs : Sizes μ P N B v) (hr : 1 ≤ r) (hT : r ≤ T) (hm : m ≤ ⌊r⌋₊) (ha : a ≤ 0)
    (hF : ∀ i d : ℤ, F i d ≤ max (((d:ℝ) - r*v) / scale μ P N B v T r) 0) (z : ℤ) :
    let A := fun ω => max (field g (chordTime μ r) m a F z ω) 0
    MemLp A 80 P ∧ eLpNorm A 80 P ≤ 1 := by
  let t := chordTime μ r
  let M := scale μ P N B v T r
  have hp : 0 < M := zero_lt_one.trans_le (scale_one hr)
  have hl := (field_law (t:=t) (m:=m) (a:=a) (F:=F) hc hg z 0).comp
    (show Measurable (fun t : ℝ => max t 0) by fun_prop)
  suffices hh : eLpNorm (fun ω => max (field g t m a F 0 ω) 0) 80 P ≤ 1 by
    have hz : eLpNorm (fun ω => max (field g t m a F z ω) 0) 80 P ≤ 1 :=
      (hl.eLpNorm_eq 80).trans_le hh
    exact ⟨(memLp_iff_eLpNorm_of_ne_zero (by norm_num : (80:ℝ≥0∞) ≠ 0)).mpr
      (hz.trans_lt ENNReal.one_lt_top),hz⟩
  refine (unit_norm hs hr hT hl.aemeasurable_snd ?_).2
  filter_upwards [field_spec hc hg he t m a F 0,on_model hc hg he] with ω hw ho
  have hn : good (N ω) := ho.2.1 ▸ ho.1.1
  have hd : exactDepth (N ω) := ho.2.1 ▸ ho.1.2
  change ‖max (field g t m a F 0 ω) 0‖ ≤ X μ N B v r ω / M
  have hn0 := div_nonneg (X_nonneg (μ:=μ) (N:=N) (B:=B) (v:=v) (r:=r) ω) hp.le
  rw [Real.norm_of_nonneg (le_max_right _ _)]
  refine max_le ?_ hn0
  rcases hw.1 with h | ⟨y,hy,x,q,hq,eq⟩
  · exact h.le.trans (ha.trans hn0)
  · have hy' : y ∈ sites r := Finset.mem_Icc.mpr (by
      have h' : (m : ℤ) ≤ ⌊r⌋₊ := by exact_mod_cast hm
      obtain ⟨h1,h2⟩ := hy
      omega)
    have hq' : (q:ℝ) ≤ chordScore μ N B r 0 y ω := flat_upper hn hd hq
    rw [eq]
    refine (hF _ _).trans (max_le (div_le_div_of_nonneg_right ?_ hp.le) hn0)
    exact (sub_le_sub hq' le_rfl).trans ((le_max_left _ _).trans (le_X hy' ω))

/-- Positive part on unit boxes. -/
def excess (v M r : ℝ) (_ q : ℤ) := max (((q:ℝ)-r*v) / M) 0

/-- Fast pairs have actual rewards, with the fallback for every slower pair. -/
def offer (v M r σ b : ℝ) (i q : ℤ) :=
  if (1-σ)*r ≤ (i:ℝ) then ((q:ℝ) - r*v) / M else -b

lemma offer_le (hb : 0 ≤ b) (i q : ℤ) : offer v M r σ b i q ≤ excess v M r i q := by
  unfold offer excess
  split
  · exact le_max_left _ _
  · exact (neg_nonpos.mpr hb).trans (le_max_right _ _)

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure P] in
lemma box_read (hc : Inputs μ Q frames labels) (hg : MeasurePreserving g P Q)
    (he : ∀ᵐ ω ∂P, tape (g ω) = (N ω,B ω)) (v M r ρ σ b : ℝ) (z : ℤ) :
    (∀ᵐ ω ∂P, IsGreatest (offers (N ω) (B ω) (chordTime μ r) v M r ρ σ b z)
      (box μ N B v M r ρ σ b z ω)) ∧
    field g (chordTime μ r) ⌊ρ*r⌋₊ (-b) (offer v M r σ b) z =ᵐ[P]
      box μ N B v M r ρ σ b z := by
  unfold Filter.EventuallyEq
  rw [← eventually_and]
  filter_upwards [field_spec hc hg he (chordTime μ r) ⌊ρ*r⌋₊ (-b)
    (offer v M r σ b) z] with ω hw
  have hu : IsGreatest (offers (N ω) (B ω) (chordTime μ r) v M r ρ σ b z)
      (field g (chordTime μ r) ⌊ρ*r⌋₊ (-b) (offer v M r σ b) z ω) := by
    constructor
    · rcases hw.1 with h | ⟨y,hy,x,q,hq,eq⟩
      · exact .inl h
      · rw [eq,offer,Int.cast_sub]
        split
        · next h => exact .inr ⟨y,hy,x,q,h,hq,rfl⟩
        · exact .inl rfl
    · rintro w (hw' | ⟨y,hy,x,q,hs,hq,eq⟩)
      · exact hw.2 (.inl hw')
      · exact hw.2 (.inr ⟨y,hy,x,q,hq,by rw [offer,Int.cast_sub,ite_eq_left hs,eq]⟩)
  exact ⟨by unfold box; rw [hu.csSup_eq]; exact hu,hu.csSup_eq.symm⟩

end TetrominoDeposition.Sh.ChordEdge.Boxes
