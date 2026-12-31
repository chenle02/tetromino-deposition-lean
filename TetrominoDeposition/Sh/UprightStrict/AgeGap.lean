/-
Le Chen. T:sh-order, I3b. The two ages, their contraction and the integrated variation.
Book, Chapter 20. Adapts Sh.Strict.AgeGap.
-/
module

public import TetrominoDeposition.Sh.UprightStrict.AgeVariation
public import TetrominoDeposition.Sh.UprightStrict.Spatial

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal

namespace TetrominoDeposition.Sh.UprightStrict

open Graphical Cell Speed

universe u

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {g : ℝ → ℝ}

/-- The run of the last T units from the profile of age z, on independent clocks. -/
def aged (N : Ω → Counts) (b : ℝ) (z T : Time) (i : ℤ) (w : Ω × Ω) : ℝ :=
  flowOf (N w.2) (flowOf (N w.1) (line b) z) T i

/-- The run from the line on the same clocks. -/
def fresh (N : Ω → Counts) (b : ℝ) (T : Time) (i : ℤ) (w : Ω × Ω) : ℝ :=
  flowOf (N w.2) (line b) T i

/-- The difference of the two runs. -/
def lead (N : Ω → Counts) (b : ℝ) (z T : Time) (i : ℤ) (w : Ω × Ω) : ℝ :=
  aged N b z T i w - fresh N b T i w

def bondGap (N : Ω → Counts) (b : ℝ) (z T : Time) (i : ℤ) (w : Ω × Ω) : ℝ :=
  |lead N b z T (i+1) w - lead N b z T i w|

/-- E|w_{z+T}(0) - w_T(0)| with the last T units of the clocks in common. -/
def ageGap (P : Measure Ω) (N : Ω → Counts) (b : ℝ) (z T : Time) : ℝ :=
  ∫ w, bondGap N b z T 0 w ∂P.prod P

lemma aged_int (hg : SpeedIs.{u} g) (hN : Clocks P N) (b : ℝ) (z T : Time) (i : ℤ) :
    Integrable (aged N b z T i) (P.prod P) ∧
      ∫ w, aged N b z T i w ∂P.prod P = height P N b (z+T) + b * i := by
  have hi := (hg Ω P N hN).2.1
  have hcut := (cut_law pathMaxima hN (line b) z).comp (flowAt_measurable pathMaxima T i)
  have e : (fun ω => flowOf (N ω) (line b) (z+T) i) =ᵐ[P]
      (fun y : Profile ℝ × Counts => flowOf y.2 y.1 T i) ∘
        fun ω => (flowOf (N ω) (line b) z, later z (N ω)) := by
    filter_upwards [search_event hN] with ω hω
    rw [flow_cut pathMaxima hω.1]
    rfl
  exact ⟨hcut.integrable_iff.1 ((height_integrable scoreMaxima hN hi (z+T) b i).congr e),
    hcut.integral_eq.symm.trans ((integral_congr_ae e).symm.trans
      (height_site pathMaxima scoreMaxima hN hi b (z+T) i))⟩

lemma fresh_int (hg : SpeedIs.{u} g) (hN : Clocks P N) (b : ℝ) (T : Time) (i : ℤ) :
    Integrable (fresh N b T i) (P.prod P) ∧
      ∫ w, fresh N b T i w ∂P.prod P = height P N b T + b * i := by
  have hi := (hg Ω P N hN).2.1
  refine ⟨(height_integrable scoreMaxima hN hi T b i).comp_snd P, ?_⟩
  have k := integral_fun_snd (μ := P) (ν := P) (fun ω => flowOf (N ω) (line b) T i)
  simp only [probReal_univ, one_smul] at k
  exact k.trans (height_site pathMaxima scoreMaxima hN hi b T i)

lemma lead_int (hg : SpeedIs.{u} g) (hN : Clocks P N) (b : ℝ) (z T : Time) (i : ℤ) :
    Integrable (lead N b z T i) (P.prod P) ∧
      ∫ w, lead N b z T i w ∂P.prod P = height P N b (z+T) - height P N b T := by
  obtain ⟨a1, a2⟩ := aged_int hg hN b z T i
  obtain ⟨f1, f2⟩ := fresh_int hg hN b T i
  refine ⟨a1.sub f1, ?_⟩
  have : ∫ w, lead N b z T i w ∂P.prod P = _ := integral_sub a1 f1
  rw [this, a2, f2]
  ring

lemma bondGap_int (hg : SpeedIs.{u} g) (hN : Clocks P N) (b : ℝ) (z T : Time) (i : ℤ) :
    Integrable (bondGap N b z T i) (P.prod P) :=
  ((lead_int hg hN b z T (i+1)).1.sub (lead_int hg hN b z T i).1).abs

omit [MeasurableSpace Ω] in
lemma bondGap_eq (b : ℝ) (z T : Time) (i : ℤ) (w : Ω × Ω) : bondGap N b z T i w =
    |grad (flowOf (N w.2) (flowOf (N w.1) (line b) z) T) i -
      grad (flowOf (N w.2) (line b) T) i| := by
  simp only [bondGap, lead, aged, fresh, grad]
  congr 1
  ring

/-- The pair of the two starts, with the later clocks. -/
lemma pair_prod (hN : Clocks P N) (b : ℝ) (z : Time) :
    Measurable (fun w : Ω × Ω => (agePair N z b w.1, w.2)) ∧
    (P.map (agePair N z b)).prod P =
      (P.prod P).map (fun w : Ω × Ω => (agePair N z b w.1, w.2)) := by
  have hA := agePair_measurable pathMaxima hN z b
  refine ⟨(hA.comp measurable_fst).prodMk measurable_snd, ?_⟩
  have k := Measure.map_prod_map P P hA measurable_id
  rw [Measure.map_id] at k
  exact k

/-- Every bond has the same mean difference. -/
lemma gap_site (hN : Clocks P N) (b : ℝ) (z T : Time) (i : ℤ) :
    ∫ w, bondGap N b z T i w ∂P.prod P = ageGap P N b z T := by
  let F : Counts × Counts → ℝ := fun w =>
    |grad (flowOf w.2 (flowOf w.1 (line b) z) T) 0 - grad (flowOf w.2 (line b) T) 0|
  have p : Measurable fun w : Counts × Counts => flowOf w.1 (line b) z :=
    Measurable.of_eval fun j => (flowAt_measurable pathMaxima z j).comp
      (measurable_const.prodMk measurable_fst)
  have m : Measurable F := by
    have a (j : ℤ) := (flowAt_measurable pathMaxima T j).comp (p.prodMk measurable_snd)
    have c (j : ℤ) : Measurable fun w : Counts × Counts => flowOf w.2 (line b) T j :=
      (flowAt_measurable pathMaxima T j).comp (measurable_const.prodMk measurable_snd)
    exact continuous_abs.measurable.comp (((a (0+1)).sub (a 0)).sub ((c (0+1)).sub (c 0)))
  have sh : Measurable fun ω => shift i (N ω) :=
    Measurable.of_eval fun j => (measurable_pi_apply (j+i)).comp hN.1
  have k := (prod_shift sh hN.1 (clock_shift hN i).map_eq hN i).comp m
  refine (integral_congr_ae ?_).trans (k.integral_eq.trans (integral_congr_ae ?_))
  · filter_upwards [Measure.quasiMeasurePreserving_fst.ae (search_event hN),
      Measure.quasiMeasurePreserving_snd.ae (search_event hN)] with w hx hy
    simp only [Function.comp_apply, F, bondGap_eq, line_shift hx.1, shift_gradient hy.1,
      line_grad_shift hy.1]
  · exact Eventually.of_forall fun w => (bondGap_eq b z T 0 w).symm

/-- A common extension of the clocks only decreases the difference. -/
lemma gap_anti (stat : UprightStationary.{u}) (hg : SpeedIs.{u} g) (hN : Clocks P N)
    (b : ℝ) (z : Time) {S T : Time}
    (hST : S ≤ T) : ageGap P N b z T ≤ ageGap P N b z S := by
  have hA := agePair_measurable pathMaxima hN z b
  have : IsProbabilityMeasure (P.map (agePair N z b)) :=
    (Measure.isProbabilityMeasure_map_iff hA.aemeasurable).mpr inferInstance
  obtain ⟨hJ, hprod⟩ := pair_prod hN b z
  obtain ⟨hint, hanti⟩ := stat.2.1 Ω P N hN (P.map (agePair N z b))
    (agePair_stationary pathMaxima scoreMaxima hN (hg Ω P N hN).2.1 z b)
  have k := hanti hST
  have kS := (hint S).1
  have kT := (hint T).1
  rw [hprod] at kS kT
  simp only [hprod] at k
  rw [integral_map hJ.aemeasurable kS, integral_map hJ.aemeasurable kT] at k
  have e (r : Time) : ageGap P N b z r = ∫ w : Ω × Ω,
      |grad (run (3/4) (N w.2) full 0 (agePair N z b w.1).1 r) 0 -
        grad (run (3/4) (N w.2) full 0 (agePair N z b w.1).2 r) 0| ∂P.prod P :=
    integral_congr_ae (Eventually.of_forall fun w => bondGap_eq b z r 0 w)
  rw [e, e]
  exact k

/-- The difference of the bonds, read from one record. -/
def gapRead (b : ℝ) (z T : Time) (n : Counts) : ℝ :=
  |grad (flowOf n (line b) (z+T)) 0 - grad (flowOf (later z n) (line b) T) 0|

lemma later_measurable (z : Time) : Measurable (later z) :=
  have ev (i : ℤ) (u : Time) : Measurable fun v : Counts => v i u :=
    (measurable_pi_apply u).comp (measurable_pi_apply i)
  Measurable.of_eval fun i => Measurable.of_eval fun u => (ev i (z+u)).sub (ev i z)

lemma grad_flow_measurable (b : ℝ) (T : Time) :
    Measurable fun n : Counts => grad (flowOf n (line b) T) 0 := by
  have h (y : ℤ) : Measurable fun n : Counts => flowOf n (line b) T y :=
    (flowAt_measurable pathMaxima T y).comp (measurable_const.prodMk measurable_id)
  exact (h (0+1)).sub (h 0)

lemma gapRead_measurable (b : ℝ) (z T : Time) : Measurable (gapRead b z T) :=
  continuous_abs.measurable.comp ((grad_flow_measurable b (z+T)).sub
    ((grad_flow_measurable b T).comp (later_measurable z)))

lemma gap_single (hg : SpeedIs.{u} g) (hN : Clocks P N) (b : ℝ) (z T : Time) :
    Integrable (fun ω => gapRead b z T (N ω)) P ∧
      ageGap P N b z T = ∫ ω, gapRead b z T (N ω) ∂P := by
  let F : Profile ℝ × Counts → ℝ := fun y =>
    |grad (flowOf y.2 y.1 T) 0 - grad (flowOf y.2 (line b) T) 0|
  have hF : Measurable F := continuous_abs.measurable.comp
    (((flowAt_measurable pathMaxima T (0+1)).sub (flowAt_measurable pathMaxima T 0)).sub
      ((grad_flow_measurable b T).comp measurable_snd))
  have hcut := (cut_law pathMaxima hN (line b) z).comp hF
  have e : (fun ω => gapRead b z T (N ω)) =ᵐ[P]
      F ∘ fun ω => (flowOf (N ω) (line b) z, later z (N ω)) := by
    filter_upwards [search_event hN] with ω hω
    simp only [gapRead, F, Function.comp]
    rw [flow_cut pathMaxima hω.1]
  have e2 : bondGap N b z T 0 =
      F ∘ fun w : Ω × Ω => (flowOf (N w.1) (line b) z, N w.2) :=
    funext fun w => bondGap_eq b z T 0 w
  have i2 := bondGap_int hg hN b z T 0
  unfold ageGap
  rw [e2] at i2 ⊢
  exact ⟨(hcut.integrable_iff.2 i2).congr e.symm,
    hcut.integral_eq.symm.trans (integral_congr_ae e).symm⟩

lemma later_add {n : Counts} (hn : good n) (s z : Time) :
    later z (later s n) = later (s+z) n := by
  funext i t
  change (n i (s+(z+t)) - n i s) - (n i (s+z) - n i s) = n i (s+z+t) - n i (s+z)
  have h1 : n i s ≤ n i (s+z) := (hn.1 i).2.1 le_self_add
  have h2 : n i (s+z) ≤ n i (s+z+t) := (hn.1 i).2.1 le_self_add
  rw [← add_assoc]
  omega

/-- The comparison of T with z+T passes through the age s+z+T. -/
lemma gap_triangle (stat : UprightStationary.{u}) (hg : SpeedIs.{u} g) (hN : Clocks P N)
    (b : ℝ) (s z T : Time) :
    ageGap P N b z T ≤ ageGap P N b (s+z) T + ageGap P N b s T := by
  have hL := later_clocks hN s
  obtain ⟨i1, e1⟩ := gap_single hg hN b (s+z) T
  obtain ⟨i2, e2⟩ := gap_single hg hN b s (z+T)
  obtain ⟨i3, e3⟩ := gap_single hg hL b z T
  have same : ∫ ω, gapRead b z T (later s (N ω)) ∂P = ∫ ω, gapRead b z T (N ω) ∂P :=
    ((later_law hN s).comp (gapRead_measurable b z T)).integral_eq
  have k : ∫ ω, gapRead b z T (later s (N ω)) ∂P ≤
      ∫ ω, (gapRead b (s+z) T (N ω) + gapRead b s (z+T) (N ω)) ∂P := by
    refine integral_mono_ae i3 (i1.add i2) ?_
    filter_upwards [search_event hN] with ω hω
    simp only [gapRead]
    rw [later_add hω.1, add_assoc s z T]
    have k := abs_sub_le (grad (flowOf (later s (N ω)) (line b) (z+T)) 0)
      (grad (flowOf (N ω) (line b) (s+(z+T))) 0)
      (grad (flowOf (later (s+z) (N ω)) (line b) T) 0)
    rw [abs_sub_comm (grad (flowOf (later s (N ω)) (line b) (z+T)) 0)
      (grad (flowOf (N ω) (line b) (s+(z+T))) 0)] at k
    linarith
  rw [integral_add i1 i2, ← e1, ← e2, same, ← (gap_single hg hN b z T).2] at k
  exact k.trans (add_le_add le_rfl (gap_anti stat hg hN b s (le_add_self : T ≤ z + T)))

/-- The mean of |w_z(j) - b| at any bond. -/
lemma moment_site (stat : UprightStationary.{u}) (hN : Clocks P N) (b : ℝ) (z : Time) (j : ℤ) :
    Integrable (fun ω => |grad (flowOf (N ω) (line b) z) j - b|) P ∧
      ∫ ω, |grad (flowOf (N ω) (line b) z) j - b| ∂P ≤ 4 * Upright.Growth.speed P N b + 2 * |b| := by
  have m : Measurable fun f : ℤ → ℝ × ℝ => |(f 0).1 - b| := by fun_prop
  have k := (ageField_law pathMaxima hN z b j).comp m
  obtain ⟨h1, h2⟩ := stat.2.2 Ω P N hN z b
  have e : ((fun f : ℤ → ℝ × ℝ => |(f 0).1 - b|) ∘ fun ω => shift j (ageField z b (N ω))) =
      fun ω => |grad (flowOf (N ω) (line b) z) j - b| := by
    funext ω
    simp only [Function.comp, shift, ageField, gradPair, zero_add]
  have e' : ((fun f : ℤ → ℝ × ℝ => |(f 0).1 - b|) ∘ fun ω => ageField z b (N ω)) =
      fun ω => |Upright.Equilibrium.bond N z b 0 ω - b| := rfl
  rw [e, e'] at k
  exact ⟨k.integrable_iff.2 (h1.sub (integrable_const b)).abs, k.integral_eq.trans_le h2⟩

/-- The profile of age z less the line. -/
def level (N : Ω → Counts) (b : ℝ) (z : Time) (k : ℤ) (ω : Ω) : ℝ :=
  flowOf (N ω) (line b) z k - b * k

lemma level_int (hg : SpeedIs.{u} g) (hN : Clocks P N) (b : ℝ) (z : Time) (k : ℤ) :
    Integrable (level N b z k) P ∧ ∫ ω, level N b z k ω ∂P = height P N b z := by
  have hi := (hg Ω P N hN).2.1
  have i1 := height_integrable scoreMaxima hN hi z b k
  refine ⟨i1.sub (integrable_const _), ?_⟩
  have : ∫ ω, level N b z k ω ∂P = _ := integral_sub i1 (integrable_const (b * (k:ℝ)))
  rw [this, height_site pathMaxima scoreMaxima hN hi]
  simp

lemma level_far (stat : UprightStationary.{u}) (hg : SpeedIs.{u} g) (hN : Clocks P N)
    (b : ℝ) (z : Time) (i k : ℤ) :
    ∫ ω, |level N b z k ω - level N b z i ω| ∂P ≤ |(k:ℝ) - i| * (4 * g b + 2 * |b|) := by
  have eg : Upright.Growth.speed P N b = g b := congrFun (hg Ω P N hN).1 b
  have up (i : ℤ) (n : ℕ) : ∫ ω, |level N b z (i+n) ω - level N b z i ω| ∂P ≤
      n * (4 * g b + 2 * |b|) := by
    induction n with
    | zero => simp
    | succ n ih =>
      obtain ⟨m1, m2⟩ := moment_site stat hN b z (i+n)
      rw [eg] at m2
      have i0 := (((level_int hg hN b z (i+n)).1.sub (level_int hg hN b z i).1).abs).add m1
      have k : ∫ ω, |level N b z (i+(n+1:ℕ)) ω - level N b z i ω| ∂P ≤
          ∫ ω, (|level N b z (i+n) ω - level N b z i ω| +
            |grad (flowOf (N ω) (line b) z) (i+n) - b|) ∂P := by
        refine integral_mono (((level_int hg hN b z _).1.sub (level_int hg hN b z i).1).abs) i0
          fun ω => ?_
        have e : level N b z (i+(n+1:ℕ)) ω - level N b z i ω =
            (level N b z (i+n) ω - level N b z i ω) +
              (grad (flowOf (N ω) (line b) z) (i+n) - b) := by
          simp only [level, grad]
          push_cast
          rw [← add_assoc]
          ring
        simp only [e]
        exact abs_add_le _ _
      refine k.trans ?_
      have : ∫ ω, (|level N b z (i+n) ω - level N b z i ω| +
          |grad (flowOf (N ω) (line b) z) (i+n) - b|) ∂P = _ :=
        integral_add ((level_int hg hN b z (i+n)).1.sub (level_int hg hN b z i).1).abs m1
      rw [this]
      push_cast
      linarith
  rcases le_total i k with h | h
  · obtain ⟨n, rfl⟩ := Int.le.dest h
    have := up i n
    rw [show ((i+n:ℤ):ℝ) - i = n by push_cast; ring, abs_of_nonneg (Nat.cast_nonneg n)]
    exact this
  · obtain ⟨n, rfl⟩ := Int.le.dest h
    have := up k n
    rw [show (k:ℝ) - ((k+n:ℤ):ℝ) = -n by push_cast; ring, abs_neg,
      abs_of_nonneg (Nat.cast_nonneg n)]
    simpa only [abs_sub_comm] using this

/-- The depth of the search from i in the last T units. -/
def deep (N : Ω → Counts) (T : Time) (i : ℤ) (ω : Ω) : ℕ :=
  depth (N ω) i (initialWindow T) .output

/-- The cost of the bonds in [0,M] on fixed later clocks, whatever the tests say. -/
def charge (N : Ω → Counts) (H : ℝ) (T : Time) (M : ℕ) (ω : Ω) : ℝ :=
  H * ∑ i ∈ Finset.range M,
    ((2 * (deep N T (i+1) ω : ℝ) + 1)^2 + (2 * (deep N T i ω : ℝ) + 1)^2)

lemma sum_far (stat : UprightStationary.{u}) (hg : SpeedIs.{u} g) (hN : Clocks P N)
    (b : ℝ) (z : Time) (i : ℤ) (D : ℕ) :
    Integrable (fun ω => ∑ k ∈ Finset.Icc (i-D) (i+D), |level N b z k ω - level N b z i ω|) P ∧
    ∫ ω, ∑ k ∈ Finset.Icc (i-(D:ℤ)) (i+D), |level N b z k ω - level N b z i ω| ∂P ≤
      (4 * g b + 2 * |b|) * ((2*D+1) * D) := by
  have hi (k : ℤ) : Integrable (fun ω => |level N b z k ω - level N b z i ω|) P :=
    ((level_int hg hN b z k).1.sub (level_int hg hN b z i).1).abs
  have H0 : 0 ≤ 4 * g b + 2 * |b| := by
    have := (hg Ω P N hN).2.2.2.2.2.2.2 b
    have := abs_nonneg b
    linarith
  refine ⟨integrable_finsetSum _ fun k _ => hi k, ?_⟩
  rw [integral_finsetSum _ fun k _ => hi k]
  have one : ∀ k ∈ Finset.Icc (i-(D:ℤ)) (i+D), ∫ ω, |level N b z k ω - level N b z i ω| ∂P ≤
      D * (4 * g b + 2 * |b|) := by
    intro k hk
    refine (level_far stat hg hN b z i k).trans (mul_le_mul_of_nonneg_right ?_ H0)
    have := Finset.mem_Icc.1 hk
    have h : |k - i| ≤ (D:ℤ) := abs_le.2 ⟨by omega, by omega⟩
    exact_mod_cast h
  refine (Finset.sum_le_card_nsmul _ _ _ one).trans (le_of_eq ?_)
  rw [Int.card_Icc, show (i + D + 1 - (i - D)).toNat = 2*D+1 by omega, nsmul_eq_mul]
  push_cast
  ring

/-- **The variation bound.** Outside E the later clocks have a common start that loses at most d
at the outputs 0 and M. -/
theorem gap_variation (stat : UprightStationary.{u}) (hg : SpeedIs.{u} g) (hN : Clocks P N)
    (b : ℝ) (z T : Time) (M : ℕ) {d : ℝ}
    {E : Set Ω} (hE : MeasurableSet E) (hd : 0 ≤ d)
    (hc : Integrable (charge N (4 * g b + 2 * |b|) T M) P)
    (hx : ∀ᵐ ω ∂P, ω ∉ E → ∃ x : ℤ, (∃ p : ℝ, best (3/4) (N ω) full 0 T x 0 = ↑p ∧
        flowOf (N ω) (line b) T 0 - (b * x + p) ≤ d) ∧
      ∃ p : ℝ, best (3/4) (N ω) full 0 T x M = ↑p ∧ flowOf (N ω) (line b) T M - (b * x + p) ≤ d) :
    M * ageGap P N b z T ≤
      2 * (height P N b (z+T) - height P N b z - height P N b T) + 4 * d +
        ∫ ω in E, charge N (4 * g b + 2 * |b|) T M ω ∂P := by
  set H := 4 * g b + 2 * |b| with hH
  have H0 : 0 ≤ H := by
    have := (hg Ω P N hN).2.2.2.2.2.2.2 b
    have := abs_nonneg b
    simp only [hH]
    linarith
  let S : Ω × Ω → ℝ := fun w => ∑ i ∈ Finset.range M, bondGap N b z T i w
  have iS : Integrable S (P.prod P) :=
    integrable_finsetSum _ fun i _ => bondGap_int hg hN b z T i
  have eS : ∫ w, S w ∂P.prod P = M * ageGap P N b z T := by
    refine (integral_finsetSum (Finset.range M) (f := fun (i : ℕ) w => bondGap N b z T i w)
      fun i _ => bondGap_int hg hN b z T i).trans ?_
    simp only [gap_site hN]
    simp
  let R : Ω × Ω → ℝ := fun w => lead N b z T 0 w + lead N b z T M w
  have iR : Integrable R (P.prod P) := (lead_int hg hN b z T 0).1.add (lead_int hg hN b z T M).1
  have eR : ∫ w, R w ∂P.prod P = 2 * (height P N b (z+T) - height P N b T) := by
    have : ∫ w, R w ∂P.prod P = _ :=
      integral_add (lead_int hg hN b z T 0).1 (lead_int hg hN b z T M).1
    rw [this, (lead_int hg hN b z T 0).2, (lead_int hg hN b z T M).2]
    ring
  have main : ∀ᵐ y ∂P, ∫ x, S (x, y) ∂P ≤ (∫ x, R (x, y) ∂P) - 2 * height P N b z + 4 * d +
      E.indicator (charge N H T M) y := by
    have a0 : ∀ᵐ y ∂P, ∀ i : ℤ, Integrable (fun x => lead N b z T i (x, y)) P :=
      ae_all_iff.2 fun i => (lead_int hg hN b z T i).1.prod_left_ae
    filter_upwards [search_event hN, a0, hx] with y hy ay hxy
    have iG (i : ℤ) : Integrable (fun x => bondGap N b z T i (x, y)) P :=
      ((ay (i+1)).sub (ay i)).abs
    have iSy : Integrable (fun x => S (x, y)) P := integrable_finsetSum _ fun i _ => iG i
    have iRy : Integrable (fun x => R (x, y)) P := (ay 0).add (ay M)
    have eRy : ∫ x, R (x, y) ∂P = ∫ x, lead N b z T 0 (x, y) ∂P + ∫ x, lead N b z T M (x, y) ∂P :=
      integral_add (ay 0) (ay M)
    have low (i : ℤ) : height P N b z ≤ ∫ x, lead N b z T i (x, y) ∂P := by
      obtain ⟨k, -, hk⟩ := run_low (T := T) hy.1 hy.2 b i
      rw [← (level_int hg hN b z k).2]
      exact integral_mono (level_int hg hN b z k).1 (ay i) fun x => hk _
    by_cases hyE : y ∈ E
    · rw [indicator_of_mem hyE]
      have bd : ∫ x, S (x, y) ∂P ≤ charge N H T M y := by
        refine (integral_finsetSum (Finset.range M) (f := fun (i : ℕ) x => bondGap N b z T i (x, y))
          fun i _ => iG i).trans_le ?_
        simp only [charge]
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ => ?_
        obtain ⟨p1, q1⟩ := sum_far stat hg hN b z (i+1) (deep N T (i+1) y)
        obtain ⟨p0, q0⟩ := sum_far stat hg hN b z i (deep N T i y)
        have f1 : Integrable (fun x => |level N b z (i+1) x - level N b z i x|) P :=
          ((level_int hg hN b z (i+1)).1.sub (level_int hg hN b z i).1).abs
        have f2 := level_far stat hg hN b z i (i+1)
        have pt : ∀ x, bondGap N b z T i (x, y) ≤
            (∑ k ∈ Finset.Icc ((i+1:ℤ)-(deep N T (i+1) y : ℤ)) ((i+1)+deep N T (i+1) y),
                |level N b z k x - level N b z (i+1) x|) +
              (∑ k ∈ Finset.Icc ((i:ℤ)-(deep N T i y : ℤ)) (i+deep N T i y),
                |level N b z k x - level N b z i x|) +
              |level N b z (i+1) x - level N b z i x| := by
          intro x
          have o1 := run_osc (T := T) hy.1 hy.2 (flowOf (N x) (line b) z) b (i+1)
          have o0 := run_osc (T := T) hy.1 hy.2 (flowOf (N x) (line b) z) b i
          have o1' : |lead N b z T (i+1) (x, y) - level N b z (i+1) x| ≤ _ := o1
          have o0' : |lead N b z T i (x, y) - level N b z i x| ≤ _ := o0
          have t1 := abs_add_three (lead N b z T (i+1) (x, y) - level N b z (i+1) x)
            (level N b z i x - lead N b z T i (x, y)) (level N b z (i+1) x - level N b z i x)
          rw [show lead N b z T (i+1) (x, y) - level N b z (i+1) x +
              (level N b z i x - lead N b z T i (x, y)) + (level N b z (i+1) x - level N b z i x) =
              lead N b z T (i+1) (x, y) - lead N b z T i (x, y) by ring,
            abs_sub_comm (level N b z i x)] at t1
          exact t1.trans (add_le_add (add_le_add o1' o0') le_rfl)
        have k := integral_mono (iG i) ((p1.add p0).add f1) pt
        have e : ∫ x, ((∑ k ∈ Finset.Icc ((i+1:ℤ)-(deep N T (i+1) y : ℤ)) ((i+1)+deep N T (i+1) y),
                |level N b z k x - level N b z (i+1) x|) +
              (∑ k ∈ Finset.Icc ((i:ℤ)-(deep N T i y : ℤ)) (i+deep N T i y),
                |level N b z k x - level N b z i x|) +
              |level N b z (i+1) x - level N b z i x|) ∂P = _ :=
          (integral_add (p1.add p0) f1).trans (congrArg₂ (· + ·) (integral_add p1 p0) rfl)
        refine (k.trans (le_of_eq e)).trans ?_
        rw [← hH] at q1 q0 f2
        rw [show ((i+1:ℤ):ℝ) - ((i:ℕ):ℤ) = 1 by push_cast; ring, abs_one, one_mul] at f2
        have n1 : (0:ℝ) ≤ deep N T (i+1) y := Nat.cast_nonneg _
        have n0 : (0:ℝ) ≤ deep N T i y := Nat.cast_nonneg _
        have ar : (2*(deep N T (i+1) y:ℝ)+1) * deep N T (i+1) y + (2*(deep N T i y:ℝ)+1) * deep N T i y
            + 1 ≤ (2 * (deep N T (i+1) y : ℝ) + 1)^2 + (2 * (deep N T i y : ℝ) + 1)^2 := by nlinarith
        have := mul_le_mul_of_nonneg_left ar H0
        linarith
      have l0 := low 0
      have lM := low M
      rw [eRy]
      linarith
    · rw [indicator_of_notMem hyE, add_zero]
      obtain ⟨x₀, h0, hM⟩ := hxy hyE
      have pt : ∀ x, S (x, y) ≤ R (x, y) - 2 * level N b z x₀ x + 4 * d := by
        intro x
        have := line_variation hy.1 (flowOf (N x) (line b) z) b d M x₀ h0 hM
        simpa [S, R, bondGap, lead, aged, fresh, level] using this
      have i1 := (level_int hg hN b z x₀).1.const_mul 2
      have k := integral_mono iSy ((iRy.sub i1).add (integrable_const (4*d))) pt
      have e : ∫ x, (R (x, y) - 2 * level N b z x₀ x + 4 * d) ∂P =
          (∫ x, R (x, y) ∂P) - 2 * height P N b z + 4 * d := by
        have e1 : ∫ x, (R (x, y) - 2 * level N b z x₀ x + 4 * d) ∂P = _ :=
          integral_add (iRy.sub i1) (integrable_const (4*d))
        have e2 : ∫ x, (R (x, y) - 2 * level N b z x₀ x) ∂P = _ := integral_sub iRy i1
        rw [e1]
        rw [e2, integral_const_mul, (level_int hg hN b z x₀).2]
        simp
      exact k.trans (le_of_eq e)
  have iE : Integrable (E.indicator (charge N H T M)) P := hc.indicator hE
  have i2 : Integrable (fun y => (∫ x, R (x, y) ∂P) - 2 * height P N b z + 4 * d) P :=
    (iR.integral_prod_right.sub (integrable_const _)).add (integrable_const _)
  have k := integral_mono_ae iS.integral_prod_right (i2.add iE) main
  rw [← integral_prod_symm S iS, eS] at k
  refine k.trans (le_of_eq ?_)
  have e1 : ∫ y, ((∫ x, R (x, y) ∂P) - 2 * height P N b z + 4 * d +
      E.indicator (charge N H T M) y) ∂P = _ := integral_add i2 iE
  have e2 : ∫ y, ((∫ x, R (x, y) ∂P) - 2 * height P N b z + 4 * d) ∂P =
      (∫ y, ∫ x, R (x, y) ∂P ∂P) - 2 * height P N b z + 4 * d := by
    have a1 : ∫ y, ((∫ x, R (x, y) ∂P) - 2 * height P N b z + 4 * d) ∂P = _ :=
      integral_add (iR.integral_prod_right.sub (integrable_const _)) (integrable_const _)
    have a2 : ∫ y, ((∫ x, R (x, y) ∂P) - 2 * height P N b z) ∂P = _ :=
      integral_sub iR.integral_prod_right (integrable_const _)
    rw [a1]
    rw [a2]
    simp
  have e3 : ∫ y, ∫ x, R (x, y) ∂P ∂P = 2 * (height P N b (z+T) - height P N b T) :=
    (integral_prod_symm R iR).symm.trans eR
  refine e1.trans ?_
  rw [e2, e3, integral_indicator hE]
  ring

end TetrominoDeposition.Sh.UprightStrict
