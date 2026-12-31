/- Le Chen. Joint stationary identity before taking limits, including the level. -/
module

public import TetrominoDeposition.Goe.GeoBrownian.Laws

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Set
namespace TetrominoDeposition.Goe.Geo.Tilt

variable {T : Type} [MeasurableSpace T] {μ : Measure T} [IsProbabilityMeasure μ]
  {w : T → Weights} {n L : ℕ}

def pin (u : Row) (x : ℤ) := u x - u 0

def exitRow (n L : ℕ) (w : Weights) (s : Sample) (x : ℤ) :=
  output n L w s (x + ray L)

def tape (n L : ℕ) (w : Weights) (s : Sample) :=
  Reverse.freshWeights (profile n s) w L

lemma stationary (hw : FairWeights μ w) (p : ℝ) (n L : ℕ) :
    IdentDistrib (fun q : T × Sample => (pin (exitRow n L (w q.1) q.2), tape n L (w q.1) q.2))
      (fun q => (scaledH n q.2, w q.1)) (μ.prod (law p)) (μ.prod (law p)) := by
  have a := Reverse.reverse_law (flipped p n) hw (profile_meas n) (start hw p n) L (-ray L)
  let F := fun q : Row × Weights => (fun i : ℤ => (q.1 (-i) - i) / height n, q.2)
  have hm : Measurable F := by unfold F; fun_prop
  convert a.comp hm using 1
  · funext q
    refine Prod.ext (funext fun i => ?_) rfl
    simp only [Function.comp_apply,F,pin,exitRow,output,zero_add,Int.cast_add]
    rw [show -(i+ray L) = -ray L + -i by ring]
    ring
  · funext q
    simp [F,profile]; rfl

lemma backwards (hw : FairWeights μ w) (p : ℝ) (hn : 0 < n) (L : ℕ) :
    ∀ᵐ q ∂μ.prod (law p), ∀ x,
      best n L true (tape n L (w q.1) q.2) (pin (exitRow n L (w q.1) q.2)) x =
        exitRow n L (w q.1) q.2 0 - scaledH n q.2 x := by
  filter_upwards [Reverse.minimum_ae (flipped p n) (start hw p n) L] with q h
  intro x
  let v := tape n L (w q.1) q.2
  let y := exitRow n L (w q.1) q.2
  let F := fun j : ℤ => Reverse.height (profile n q.2) (w q.1) L (-j) - 2*L - j -
    (centred v x 0 L j + v (x,0) - v (j,L))
  have hm : IsLeast (F '' Icc x (x+L)) (H n q.2 x - x) := by
    simpa only [F,v,tape,sub_zero,profile,neg_neg] using h x 0
  have e (k : ℤ) : offer n L true v (pin y) x k = y 0 - F (k+ray L) / height n := by
    simp only [offer,pin,bill,↓reduceIte,F,y,exitRow,output,scaled,height]
    ring
  apply (best_spec n L true v (pin y) x).unique
  obtain ⟨⟨j,⟨hl,hr⟩,he⟩,hu⟩ := hm
  refine ⟨⟨j-ray L,?_,?_⟩,?_⟩
  · simp only [window,↓reduceIte,mem_Icc]; omega
  · rw [e,sub_add_cancel,he]; rfl
  · rintro _ ⟨k,hk,rfl⟩
    simp only [window,↓reduceIte,mem_Icc] at hk

    rw [e]
    have ht : H n q.2 x - x ≤ F (k+ray L) := hu ⟨k+ray L,⟨by omega,by omega⟩,rfl⟩
    exact sub_le_sub_left (div_le_div_of_nonneg_right ht (height_pos hn).le) _

def restore (n L : ℕ) (q : Row × Weights) : Row × Row :=
  let y := best n L true q.2 q.1
  (fun x => y 0 - y x, fun x => q.1 x + y 0)

lemma restore_read (n L : ℕ) : Measurable (restore n L) := by
  have h := best_read n L true
  exact (Measurable.of_eval fun x => (h 0).sub (h x)).prodMk
    (Measurable.of_eval fun x => ((measurable_pi_apply x).comp measurable_fst).add (h 0))

theorem lattice_pair (hw : FairWeights μ w) (p : ℝ) (hn : 0 < n) (L : ℕ) :
    IdentDistrib (fun q : T × Sample => (scaledH n q.2, exitRow n L (w q.1) q.2))
      (fun q => restore n L (scaledH n q.2, w q.1)) (μ.prod (law p)) (μ.prod (law p)) := by
  have a := (stationary hw p n L).comp (restore_read n L)
  refine (IdentDistrib.of_ae_eq a.aemeasurable_fst ?_).symm.trans a
  filter_upwards [backwards hw p hn L] with q h
  have h₀ : scaledH n q.2 0 = 0 := by simp [scaledH,H]
  apply Prod.ext <;> funext i <;> simp only [Function.comp_apply,restore,h,h₀,pin] <;> ring

end TetrominoDeposition.Goe.Geo.Tilt
