/-
Le Chen. General jars. The finite support of a tilted catalogue launch.
-/
module

public import TetrominoDeposition.Sh.Speed.MomentTarget
public import TetrominoDeposition.Cell.RealRow

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Sh.Speed

open Graphical Cell

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {M : Ω → Marks} {μ : Measure Mark} [IsProbabilityMeasure μ]
  {A : Finset ℤ} {F : Profile ℝ → ℝ} {u U θ t : ℝ}

variable {p : ℤ × Mark} {i : ℤ}

lemma reader_bounds {g : Mark} {c : ℤ} (hc : c ∈ readers g) : -1 ≤ c ∧ c ≤ 4 :=
  Finset.mem_Icc.mp (Finset.mem_filter.mp hc).1

lemma launch_max (h : i - p.1 ∈ footprint p.2) (u : ℝ) (f : Profile ℝ) :
    IsGreatest ((fun c => f (p.1+c) + u * ((p.1+c : ℤ) : ℝ) +
        weight p.2 (i-p.1) c - u * i) '' (readers p.2 : Set ℤ)) (launch u p f i) := by
  rw [launch, ite_eq_left h]
  obtain ⟨⟨c,hc,he⟩,hm⟩ := real_row h (fun c => f (p.1+c) + u * ((p.1+c : ℤ) : ℝ))
  refine ⟨⟨c,hc,congrArg (fun x : ℝ => x - u * i) he⟩, ?_⟩
  rintro _ ⟨j,hj,rfl⟩
  exact sub_le_sub (hm (mem_image_of_mem _ hj)) le_rfl

lemma launch_ge (u : ℝ) (p : ℤ × Mark) (f : Profile ℝ) : f ≤ launch u p f := by
  intro i
  by_cases h : i - p.1 ∈ footprint p.2
  · obtain ⟨hr,hw,_⟩ := step_bounds _ _ h
    have hi := (launch_max h u f).2 (mem_image_of_mem _ hr)
    have hp : (1:ℝ) ≤ weight p.2 (i-p.1) (i-p.1) := by exact_mod_cast hw
    simp only [add_sub_cancel] at hi
    linarith
  · exact (ite_eq_right h).symm.le

lemma launch_mono' (u : ℝ) (p : ℤ × Mark) : Monotone (launch u p) := by
  intro f g he i
  by_cases h : i - p.1 ∈ footprint p.2
  · obtain ⟨c,hc,heq⟩ := (launch_max h u f).1
    rw [← heq]
    exact le_trans (by dsimp; gcongr; exact he _) ((launch_max h u g).2 (mem_image_of_mem _ hc))
  · simp only [launch, ite_eq_right h]; exact he i

lemma launch_translate (u : ℝ) (p : ℤ × Mark) (f : Profile ℝ) (a : ℝ) :
    launch u p (fun i => f i + a) = fun i => launch u p f i + a := by
  funext i
  by_cases h : i - p.1 ∈ footprint p.2
  · have hi := launch_max h u f
    have hj := launch_max h u (fun i => f i + a)
    obtain ⟨c,hc,he⟩ := hi.1
    obtain ⟨d,hd,hk⟩ := hj.1
    linarith only [he,hk,hi.2 (mem_image_of_mem _ hd),hj.2 (mem_image_of_mem _ hc)]
  · simp [launch,h]

lemma launch_measurable (u : ℝ) (p : ℤ × Mark) : Measurable (launch u p) := by
  apply measurable_pi_iff.mpr
  intro i
  by_cases h : i - p.1 ∈ footprint p.2
  · simp only [launch, ite_eq_left h]
    exact ((real_row_meas h).comp (measurable_pi_iff.mpr fun c =>
      (measurable_pi_apply _).add measurable_const)).sub measurable_const
  · simp only [launch, ite_eq_right h]; exact measurable_pi_apply i

lemma launch_read (hf : LocalRead A F) (u : ℝ) (p : ℤ × Mark) :
    LocalRead (expanded A p) (F ∘ launch u p) := by
  refine ⟨hf.nonempty.mono Finset.subset_union_left, hf.measurable.comp (launch_measurable _ _),
    ?_, hf.mono.comp (launch_mono' _ _), ?_⟩
  · intro f g he
    apply hf.agrees
    intro i hi
    simp only [launch]
    split
    · next h =>
      congr 1
      apply reads_real _ _ h
      intro c hc
      have := reader_bounds hc
      rw [he (show p.1+c ∈ (expanded A p : Set ℤ) from
        Finset.mem_union_right _ (Finset.mem_Icc.mpr (by omega)))]
    · exact he (Finset.mem_union_left _ hi)
  · intro f c
    simp only [comp_apply,launch_translate,hf.add_const]

end TetrominoDeposition.Sh.Speed
