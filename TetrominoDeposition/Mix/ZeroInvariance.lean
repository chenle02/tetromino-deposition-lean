/-
Le Chen. The local limits at fraction zero are stationary in space and invariant under the
evolution. At the age s the clocks and the noise start again: what comes after s is
independent of the heights at s and has the first law. So evolving by t moves the ages from
[0,T] to [t,T+t], and the average over the age changes by O(t/T). The limit is taken on local
tests: the evolution reads a finite window, whose size depends on the clocks alone. No
convexity is used here. Book, Chapter 14, proof of L:power-invariant, Step 2.
-/
module

public import TetrominoDeposition.Mix.ZeroShift
public import TetrominoDeposition.Mix.ZeroLimit
public import TetrominoDeposition.Mix.BandPast
public import TetrominoDeposition.Speed.CylinderLaw
import TetrominoDeposition.Speed.DynamicsLaw
import TetrominoDeposition.Speed.CostMean
import TetrominoDeposition.Cell.RestartInputs
import TetrominoDeposition.Mix.PathCount

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Mix.ZeroRays

open Graphical Cell Speed Ages

/-- The clocks and the noise after the age s, counted from there. -/
def later (s : Time) (x : Counts × Noise) : Counts × Noise :=
  (fun i r => x.1 i (s+r) - x.1 i s,fun i r => x.2 i (s+r) - x.2 i s)

/-- The clocks and the noise up to the age s, constant afterwards. -/
def earlier (s : Time) (x : Counts × Noise) : Counts × Noise :=
  (fun i r => x.1 i (min r s),fun i r => x.2 i (min r s) - x.2 i 0)

/-- The profile p, slope v removed, evolved to the age t. The slope is removed again. -/
def stepAt (v : ℝ) (t : Time) (p : Profile ℝ) (x : Counts × Noise) : Profile ℝ :=
  fun y => reader (x.1,x.2,fun i => p i + v * i) y t - v * y

section Path

variable {n : Counts} {w : Noise}

lemma evolveAt_step (h : Regular n w) (v t : ℝ) (p : Profile ℝ) :
    evolveAt n w v t p = stepAt v t.toNNReal p (n,w) :=
  funext fun y => by simp only [evolveAt, stepAt, evolve_reader h]

lemma stepAt_measurable (v : ℝ) (t : Time) :
    Measurable fun z : Profile ℝ × (Counts × Noise) => stepAt v t z.1 z.2 := by
  have m : Measurable fun z : Profile ℝ × (Counts × Noise) => fun i : ℤ => z.1 i + v * i :=
    Measurable.of_eval fun i => ((measurable_pi_apply i).comp measurable_fst).add_const _
  exact Measurable.of_eval fun y => ((reader_measurable y t).comp
    (measurable_snd.fst.prodMk (measurable_snd.snd.prodMk m))).sub_const _

/-- Limits from the left after a change of the origin. -/
lemma left_shift {β : Type*} [TopologicalSpace β] {g : Time → β} {y : β} {s r : Time}
    (hy : Tendsto g (𝓝[<] (s+r)) (𝓝 y)) : Tendsto (fun q => g (s+q)) (𝓝[<] r) (𝓝 y) := by
  refine hy.comp (tendsto_nhdsWithin_iff.2 ⟨?_,?_⟩)
  · exact ((continuous_const.add continuous_id).tendsto r).mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with q hq
    exact add_lt_add_right hq s

lemma cadlag_shift {g : Time → ℝ} (hg : IsCadlag g) (s : Time) (c : ℝ) :
    IsCadlag fun r => g (s+r) - c := by
  refine ⟨fun r => ?_,fun r => ?_⟩
  · refine Tendsto.sub_const (Tendsto.comp (hg.1 (s+r)) (tendsto_nhdsWithin_iff.2 ⟨?_,?_⟩)) c
    · exact ((continuous_const.add continuous_id).tendsto r).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with q hq
      exact add_lt_add_right hq s
  · obtain ⟨y,hy⟩ := hg.2 (s+r)
    exact ⟨y - c,(left_shift hy).sub_const c⟩

lemma Regular.later (h : Regular n w) (s : Time) :
    Regular (later s (n,w)).1 (later s (n,w)).2 :=
  ⟨elapsed_good h.1 s,fun i => cadlag_shift (h.2 i) s _⟩

/-- The heights after s are the heights from the profile at s, on the later inputs. -/
lemma reader_restart (h : Regular n w) (f : Profile ℝ) (s r : Time) (x : ℤ) :
    reader (n,w,f) x (s+r) = reader ((later s (n,w)).1,(later s (n,w)).2,
      fun i => reader (n,w,f) i s) x r := by
  have hp := reader_path h f
  have p : NoisePath 0 (later s (n,w)).1 (later s (n,w)).2 (fun i => reader (n,w,f) i s)
      (fun i r => reader (n,w,f) i (s+r)) := by
    intro i
    have mono := (h.1.1 i).2.1
    refine ⟨by simp only [add_zero],?_,fun a b hab e => ?_,fun t ht hr => ?_⟩
    · simpa only [sub_zero] using cadlag_shift (hp i).2.1 s 0
    · have h₁ : n i s ≤ n i (s+a) := mono le_self_add
      have h₂ : n i s ≤ n i (s+b) := mono le_self_add
      have e' : n i (s+a) = n i (s+b) := by
        simp only [ZeroRays.later] at e
        omega
      have := (hp i).2.2.1 (s+a) (s+b) (add_le_add le_rfl hab) e'
      simp only [ZeroRays.later]
      linarith
    · have hst : 0 < s + t := ht.trans_le le_add_self
      have hne := nhdsLT_neBot_of_exists_lt ⟨0,ht⟩
      have hne' := nhdsLT_neBot_of_exists_lt ⟨0,hst⟩
      have left (j : ℤ) : leftLim (fun r => reader (n,w,f) j (s+r)) t =
          leftLim (reader (n,w,f) j) (s+t) := by
        obtain ⟨y,hy⟩ := (hp j).2.1.tendsto_nhdsLT (s+t)
        rw [leftLim_eq_of_tendsto hy,leftLim_eq_of_tendsto (left_shift hy)]
      have ring' : leftLim (n i) (s+t) < n i (s+t) := by
        have hy := mono.tendsto_leftLim (s+t)
        have hc : Tendsto (fun k : ℕ => k - n i s) (𝓝 (leftLim (n i) (s+t)))
            (𝓝 (leftLim (n i) (s+t) - n i s)) := continuous_of_discreteTopology.tendsto _
        have e : leftLim ((ZeroRays.later s (n,w)).1 i) t = leftLim (n i) (s+t) - n i s :=
          leftLim_eq_of_tendsto (hc.comp (left_shift hy))
        rw [e] at hr
        simp only [ZeroRays.later] at hr
        omega
      simp only [left]
      exact (hp i).2.2.2 (s+t) hst ring'
  exact congrFun (congrFun (reader_unique (h.later s) p) x) r

/-- The pinned profile starts again from the pinned profile at s. -/
lemma pin_restart (h : Regular n w) (v : ℝ) (s r : Time) (p : Profile ℝ) :
    repin (stepAt v (s+r) p (n,w)) =
      repin (stepAt v r (repin (stepAt v s p (n,w))) (later s (n,w))) := by
  have key (y : ℤ) : stepAt v r (repin (stepAt v s p (n,w))) (later s (n,w)) y =
      stepAt v (s+r) p (n,w) y - stepAt v s p (n,w) 0 := by
    have e : (fun i : ℤ => repin (stepAt v s p (n,w)) i + v * i) = fun i : ℤ =>
        reader (n,w,fun i => p i + v * i) i s + -stepAt v s p (n,w) 0 := by
      funext i
      simp only [repin, stepAt]
      ring
    have c := reader_const (h.later s) (fun i => reader (n,w,fun i => p i + v * i) i s)
      (-stepAt v s p (n,w) 0) y r
    rw [← reader_restart h] at c
    change reader ((later s (n,w)).1,(later s (n,w)).2,
      fun i : ℤ => repin (stepAt v s p (n,w)) i + v * i) y r - v * y = _
    rw [e,c]
    simp only [stepAt]
    ring
  funext y
  simp only [repin]
  rw [key y,key 0]
  ring

/-- The heights at s read from the earlier inputs. -/
lemma flow_earlier (x : Counts × Noise) (f : Profile ℝ) (s : Time) (y : ℤ) :
    noiseFlow 0 ((earlier s x).1,(earlier s x).2,f) y s = noiseFlow 0 (x.1,x.2,f) y s := by
  have ht (m i : ℕ) (hi : i ≤ m) : tick 0 (mesh 0 s m) i ≤ s := by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · obtain rfl := Nat.le_zero.mp hi
      simp
    · exact (tick_mono 0 _ hi).trans (tick_end bot_le hm).le
  unfold noiseFlow
  congr 1
  funext m
  refine (grid_congr (m := m) (fun z i hi => ?_) (fun z i hi => ?_) m le_rfl y).symm
  · simp [earlier, min_eq_left (ht m i hi)]
  · simp [earlier, min_eq_left (ht m i hi)]

/-- The pinned profile from the line at the age s, as a function of the inputs. -/
def lineAt (v : ℝ) (s : Time) (x : Counts × Noise) : Profile ℝ :=
  repin fun y => noiseFlow 0 (x.1,x.2,fun i => (0 : Profile ℝ) i + v * i) y s - v * y

lemma lineAt_measurable (v : ℝ) (s : Time) : Measurable (lineAt v s) :=
  repin_continuous.measurable.comp (Measurable.of_eval fun y =>
    ((noiseFlow_measurable 0 y s).comp
      (measurable_fst.prodMk (measurable_snd.prodMk measurable_const))).sub_const _)

lemma lineAt_step (h : Regular n w) (v : ℝ) (s : Time) :
    lineAt v s (n,w) = repin (stepAt v s 0 (n,w)) := by
  simp only [lineAt]
  rw [reader_unique h (flow_path h.1 h.2 0 fun i => (0 : Profile ℝ) i + v * i)]
  rfl

lemma lineAt_earlier (v : ℝ) (s : Time) (x : Counts × Noise) :
    lineAt v s (earlier s x) = lineAt v s x := by
  simp only [lineAt, flow_earlier]

end Path

section Law

variable {S : Type*} [MeasurableSpace S] {P : Measure S} [IsProbabilityMeasure P]
  {N : S → Counts} {W : S → Noise}

/-- Independence at each member of an independent family gives independence of the two
families. -/
lemma split_family {ι E : Type*} [MeasurableSpace E] {A B : ι → S → E}
    (mA : ∀ i, Measurable (A i)) (mB : ∀ i, Measurable (B i))
    (site : ∀ i, IndepFun (A i) (B i) P) (all : iIndepFun (fun i ω => (A i ω,B i ω)) P) :
    IndepFun (fun ω i => A i ω) (fun ω i => B i ω) P := by
  classical
  let Z : ι → Bool → S → E := fun i b ω => if b then B i ω else A i ω
  have e₀ (i : ι) : Z i false = A i := by funext ω; simp [Z]
  have e₁ (i : ι) : Z i true = B i := by funext ω; simp [Z]
  have hZ (i b) : Measurable (Z i b) := by
    cases b
    · rw [e₀]; exact mA i
    · rw [e₁]; exact mB i
  have two (i : ι) : iIndepFun (Z i) P := pair_indep (by rw [e₀,e₁]; exact site i)
  have pack : iIndepFun (fun i ω b => Z i b ω) P := by
    refine all.comp (fun _ (x : E × E) (b : Bool) => if b then x.2 else x.1) fun i => ?_
    refine Measurable.of_eval fun b => ?_
    cases b
    · exact measurable_fst
    · exact measurable_snd
  have every : iIndepFun (fun (p : ι × Bool) ω => Z p.1 p.2 ω) P :=
    iIndepFun_uncurry' hZ pack two
  have h : IndepFun (fun ω i => Z i false ω) (fun ω i => Z i true ω) P := by
    refine IndepFun.process_indepFun_process (fun i => hZ i false) (fun i => hZ i true)
      fun I J => ?_
    have h₃ := every.indepFun_finset (I ×ˢ {false}) (J ×ˢ {true})
      (Finset.disjoint_left.mpr fun p h₁ h₂ => by
        have := (Finset.mem_product.mp h₁).2; have := (Finset.mem_product.mp h₂).2
        simp_all) fun p => hZ _ _
    exact h₃.comp (φ := fun y (i : I) => y ⟨(i,false),by simp⟩)
      (ψ := fun y (i : J) => y ⟨(i,true),by simp⟩)
      (Measurable.of_eval fun i => measurable_pi_apply _)
      (Measurable.of_eval fun i => measurable_pi_apply _)
  simpa only [e₀, e₁] using h

lemma clock_read (i : ℤ) (r : Time) : Measurable fun x : Counts × Noise => x.1 i r :=
  (measurable_pi_apply r).comp ((measurable_pi_apply i).comp measurable_fst)

lemma noise_read (i : ℤ) (r : Time) : Measurable fun x : Counts × Noise => x.2 i r :=
  (measurable_pi_apply r).comp ((measurable_pi_apply i).comp measurable_snd)

lemma later_measurable (s : Time) : Measurable (later s) :=
  Measurable.prodMk
    (Measurable.of_eval fun i => Measurable.of_eval fun r =>
      (clock_read i (s+r)).sub (clock_read i s))
    (Measurable.of_eval fun i => Measurable.of_eval fun r =>
      (noise_read i (s+r)).sub (noise_read i s))

lemma earlier_measurable (s : Time) : Measurable (earlier s) :=
  Measurable.prodMk
    (Measurable.of_eval fun i => Measurable.of_eval fun r => clock_read i (min r s))
    (Measurable.of_eval fun i => Measurable.of_eval fun r =>
      (noise_read i (min r s)).sub (noise_read i 0))

omit [IsProbabilityMeasure P] in
lemma pair_measurable (h : BrownianClocks P N W) : Measurable fun ω => (N ω,W ω) :=
  h.1.1.prodMk h.2.1

/-- The inputs after s are independent of the inputs up to s. -/
lemma cut_indep (h : BrownianClocks P N W) (s : Time) :
    IndepFun (fun ω => earlier s (N ω,W ω)) (fun ω => later s (N ω,W ω)) P := by
  have me : Measurable fun ω => earlier s (N ω,W ω) :=
    (earlier_measurable s).comp (pair_measurable h)
  have ml : Measurable fun ω => later s (N ω,W ω) :=
    (later_measurable s).comp (pair_measurable h)
  -- the clocks
  have a : IndepFun (fun ω => (earlier s (N ω,W ω)).1) (fun ω => (later s (N ω,W ω)).1) P :=
    (cut_inputs (cell_inputs (all_marked h.1)) s).1.comp measurable_fst measurable_fst
  -- the noise, first at one site
  have b : IndepFun (fun ω => (earlier s (N ω,W ω)).2) (fun ω => (later s (N ω,W ω)).2) P := by
    refine split_family (A := fun i ω => (earlier s (N ω,W ω)).2 i)
      (B := fun i ω => (later s (N ω,W ω)).2 i)
      (fun i => (measurable_pi_apply i).comp me.snd) (fun i => (measurable_pi_apply i).comp ml.snd)
      (fun i => ?_) ?_
    · exact ((h.2.2.2.2 i).toIsPreBrownianReal.indepFun_shift s).symm.comp
        (φ := fun (y : Iic s → ℝ) (r : Time) => y ⟨min r s,min_le_right r s⟩ -
          y ⟨0,(zero_le : (0 : Time) ≤ s)⟩) (ψ := id)
        (Measurable.of_eval fun r =>
          (measurable_pi_apply (⟨min r s,min_le_right r s⟩ : Iic s)).sub
            (measurable_pi_apply (⟨0,(zero_le : (0 : Time) ≤ s)⟩ : Iic s)))
        measurable_id
    · refine h.2.2.2.1.comp (fun _ (y : Time → ℝ) => ((fun r => y (min r s) - y 0 : Time → ℝ),
        (fun r => y (s+r) - y s : Time → ℝ))) fun _ => ?_
      exact (Measurable.of_eval fun r =>
          (measurable_pi_apply (min r s)).sub (measurable_pi_apply (0 : Time))).prodMk
        (Measurable.of_eval fun r => (measurable_pi_apply (s+r)).sub (measurable_pi_apply s))
  -- both together: a family of two members, each with one trivial coordinate
  let A : Bool → S → Counts × Noise := fun e ω =>
    if e then (0,(earlier s (N ω,W ω)).2) else ((earlier s (N ω,W ω)).1,0)
  let B : Bool → S → Counts × Noise := fun e ω =>
    if e then (0,(later s (N ω,W ω)).2) else ((later s (N ω,W ω)).1,0)
  have l : Measurable fun x : Counts => (x,(0 : Noise)) := measurable_id.prodMk measurable_const
  have r : Measurable fun x : Noise => ((0 : Counts),x) := measurable_const.prodMk measurable_id
  have c := split_family (P := P) (A := A) (B := B)
    (fun e => by cases e; exacts [l.comp me.fst,r.comp me.snd])
    (fun e => by cases e; exacts [l.comp ml.fst,r.comp ml.snd])
    (fun e => by cases e; exacts [a.comp l l,b.comp r r]) (by
      have mN : Measurable fun n : Counts => ((((earlier s (n,(0 : Noise))).1,0),
          ((later s (n,(0 : Noise))).1,0)) : (Counts × Noise) × (Counts × Noise)) :=
        have t : Measurable fun n : Counts => (n,(0 : Noise)) := l
        (l.comp ((earlier_measurable s).comp t).fst).prodMk
          (l.comp ((later_measurable s).comp t).fst)
      have mW : Measurable fun w : Noise => (((0,(earlier s ((0 : Counts),w)).2),
          (0,(later s ((0 : Counts),w)).2)) : (Counts × Noise) × (Counts × Noise)) :=
        have t : Measurable fun w : Noise => ((0 : Counts),w) := r
        (r.comp ((earlier_measurable s).comp t).snd).prodMk
          (r.comp ((later_measurable s).comp t).snd)
      exact pair_indep (h.2.2.1.comp mN mW))
  have k : Measurable fun y : Bool → Counts × Noise => ((y false).1,(y true).2) :=
    (measurable_pi_apply false).fst.prodMk (measurable_pi_apply true).snd
  exact c.comp k k

/-- The inputs after s have the law of the inputs. -/
lemma later_law (h : BrownianClocks P N W) (s : Time) :
    P.map (fun ω => later s (N ω,W ω)) = P.map fun ω => (N ω,W ω) := by
  have ml : Measurable fun ω => later s (N ω,W ω) :=
    (later_measurable s).comp (pair_measurable h)
  have a : P.map (fun ω => (later s (N ω,W ω)).1) = P.map N :=
    ((cut_inputs (cell_inputs (all_marked h.1)) s).2.comp measurable_fst).map_eq
  have m₁ : Measurable fun (y : Time → ℝ) (r : Time) => y (s+r) - y s :=
    Measurable.of_eval fun r => (measurable_pi_apply _).sub (measurable_pi_apply _)
  have b : P.map (fun ω => (later s (N ω,W ω)).2) = P.map W :=
    (independent_family (X := fun i ω => (later s (N ω,W ω)).2 i) (Y := fun i ω => W ω i)
      (h.2.2.2.1.comp (fun _ => fun (y : Time → ℝ) (r : Time) => y (s+r) - y s) fun _ => m₁)
      h.2.2.2.1 (fun i => (measurable_pi_apply i).comp ml.snd) (fun i => h.2.1.eval) fun i =>
        brownian_law ((measurable_pi_apply i).comp ml.snd) h.2.1.eval ((h.2.2.2.2 i).shift s)
          (h.2.2.2.2 i)).map_eq
  have ind : IndepFun (fun ω => (later s (N ω,W ω)).1) (fun ω => (later s (N ω,W ω)).2) P := by
    refine h.2.2.1.comp (φ := fun n : Counts => (later s (n,(0 : Noise))).1)
      (ψ := fun w : Noise => (later s ((0 : Counts),w)).2) ?_ ?_
    · exact ((later_measurable s).comp (measurable_id.prodMk measurable_const)).fst
    · exact ((later_measurable s).comp (measurable_const.prodMk measurable_id)).snd
  have e₁ := (indepFun_iff_map_prod_eq_prod_map_map ml.fst.aemeasurable ml.snd.aemeasurable).1 ind
  have e₂ := (indepFun_iff_map_prod_eq_prod_map_map h.1.1.aemeasurable
    h.2.1.aemeasurable).1 h.2.2.1
  rw [a,b,← e₂] at e₁
  exact e₁

/-- The mean of a test of the profile at s and the later inputs. -/
theorem restart_mean (h : BrownianClocks P N W) (v : ℝ) (s : Time)
    {F : Profile ℝ × (Counts × Noise) → ℝ} (hF : Measurable F) {M : ℝ} (hM : ∀ z, |F z| ≤ M) :
    ∫ ω, F (lineAt v s (N ω,W ω),later s (N ω,W ω)) ∂P =
      ∫ ω, ∫ ω', F (lineAt v s (N ω,W ω),(N ω',W ω')) ∂P ∂P := by
  have mp := pair_measurable h
  have mq : Measurable fun ω => lineAt v s (N ω,W ω) := (lineAt_measurable v s).comp mp
  have ml : Measurable fun ω => later s (N ω,W ω) := (later_measurable s).comp mp
  have ind : IndepFun (fun ω => lineAt v s (N ω,W ω)) (fun ω => later s (N ω,W ω)) P := by
    have := (cut_indep h s).comp (lineAt_measurable v s) measurable_id
    simpa only [Function.comp_def, lineAt_earlier, id_eq] using this
  have e := (indepFun_iff_map_prod_eq_prod_map_map mq.aemeasurable ml.aemeasurable).1 ind
  have e' := later_law h s
  have := (Measure.isProbabilityMeasure_map_iff (μ := P) mq.aemeasurable).2 inferInstance
  have := (Measure.isProbabilityMeasure_map_iff (μ := P) mp.aemeasurable).2 inferInstance
  calc _ = ∫ z, F z ∂P.map fun ω => (lineAt v s (N ω,W ω),later s (N ω,W ω)) :=
        (integral_map (mq.prodMk ml).aemeasurable hF.aestronglyMeasurable).symm
    _ = ∫ z, F z ∂(P.map fun ω => lineAt v s (N ω,W ω)).prod (P.map fun ω => (N ω,W ω)) := by
        rw [← e',← e]
    _ = ∫ p, ∫ x, F (p,x) ∂P.map (fun ω => (N ω,W ω)) ∂P.map fun ω => lineAt v s (N ω,W ω) :=
        integral_prod _ (Integrable.of_bound hF.aestronglyMeasurable M
          (Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact hM z))
    _ = ∫ ω, ∫ x, F (lineAt v s (N ω,W ω),x) ∂P.map (fun ω => (N ω,W ω)) ∂P :=
        integral_map mq.aemeasurable
          (hF.stronglyMeasurable.integral_prod_right').aestronglyMeasurable
    _ = _ := by
        refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
        exact integral_map mp.aemeasurable
          (hF.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable

end Law

section Window

variable {n : Counts} {w : Noise}

/-- On fixed inputs a height is a continuous function of the profile. -/
lemma reader_continuous (h : Regular n w) (t : Time) (y : ℤ) :
    Continuous fun f : Profile ℝ => reader (n,w,f) y t := by
  classical
  have fin := (reader_greatest h 0 (zero_le : (0 : Time) ≤ t) y).1
  have hR : fin.toFinset.Nonempty := by
    obtain ⟨⟨p,hp,-⟩,-⟩ := reader_top h 0 t y
    exact ⟨p,fin.mem_toFinset.2 hp⟩
  have e : (fun f : Profile ℝ => reader (n,w,f) y t) = fun f =>
      fin.toFinset.sup' hR fun p => f p.2.1 + p.2.2 := by
    funext f
    obtain ⟨⟨p,hp,e⟩,ub⟩ := reader_top h f t y
    refine le_antisymm ?_ (Finset.sup'_le _ _ fun q hq => ub ⟨q,fin.mem_toFinset.1 hq,rfl⟩)
    rw [← e]
    exact Finset.le_sup' (fun p : List ℤ × ℤ × ℝ => f p.2.1 + p.2.2) (fin.mem_toFinset.2 hp)
  rw [e]
  exact Continuous.finset_sup'_apply hR fun p _ => (continuous_apply p.2.1).add continuous_const

lemma stepAt_continuous (h : Regular n w) (v : ℝ) (t : Time) :
    Continuous fun p : Profile ℝ => stepAt v t p (n,w) :=
  continuous_pi fun y => ((reader_continuous h t y).comp (tilt_continuous v)).sub continuous_const

/-- A height reads the profile within the search depth of its site. -/
lemma reader_local (h : Regular n w) (hd : exactDepth n) {f g : Profile ℝ} {t : Time} {y : ℤ}
    (e : ∀ z : ℤ, |z - y| ≤ (depthAt n t y : ℤ) → f z = g z) :
    reader (n,w,f) y t = reader (n,w,g) y t := by
  have a := reader_top h f t y
  have im : (fun p : List ℤ × ℤ × ℝ => f p.2.1 + p.2.2) '' noiseRoutes 0 n w 0 t y =
      (fun p : List ℤ × ℤ × ℝ => g p.2.1 + p.2.2) '' noiseRoutes 0 n w 0 t y := by
    refine image_congr fun p hp => ?_
    obtain ⟨hs,hz⟩ := route_search hp
    have hlen : p.1.length ≤ depthAt n t y :=
      (hd .output {0} {-1,0,1} 0 t (zero_le : (0 : Time) ≤ t) y p.1.length).mp hs
    rw [e p.2.1 (hz.trans (by exact_mod_cast hlen))]
  rw [im] at a
  exact a.unique (reader_top h g t y)

/-- The size of the window read by the sites of J, a function of the clocks. -/
def radiusOf (n : Counts) (t : Time) (J : Finset ℤ) : ℕ := ∑ y ∈ J, (y.natAbs + depthAt n t y)

lemma stepAt_cut (h : Regular n w) (hd : exactDepth n) (v : ℝ) {t : Time} {J : Finset ℤ} {k : ℕ}
    (hk : radiusOf n t J ≤ k) (p : Profile ℝ) {y : ℤ} (hy : y ∈ J) :
    stepAt v t p (n,w) y = stepAt v t (cutTo k p) (n,w) y := by
  simp only [stepAt]
  rw [reader_local h hd fun z hz => ?_]
  have h₁ : y.natAbs + depthAt n t y ≤ k :=
    (Finset.single_le_sum (f := fun y : ℤ => y.natAbs + depthAt n t y) (fun _ _ => Nat.zero_le _)
      hy).trans hk
  have h₂ : z ∈ Finset.Icc (-(k:ℤ)) k := by
    rw [abs_le] at hz
    rw [Finset.mem_Icc]
    omega
  simp only [cutTo, ite_eq_left h₂]

end Window

section Limit

variable {S : Type*} [MeasurableSpace S] {P : Measure S} [IsProbabilityMeasure P]
  {N : S → Counts} {W : S → Noise} {v : ℝ} {μ : Measure (Profile ℝ)}

lemma mean_bound {Z : Type*} [MeasurableSpace Z] {κ : Measure Z} [IsProbabilityMeasure κ]
    {φ : Z → ℝ} {M : ℝ} (h : ∀ᵐ z ∂κ, |φ z| ≤ M) : |∫ z, φ z ∂κ| ≤ M := by
  simpa only [Real.norm_eq_abs, probReal_univ, mul_one] using
    norm_integral_le_of_norm_le_const (μ := κ) (f := φ) h

lemma mean_close {Z : Type*} [MeasurableSpace Z] {κ : Measure Z} [IsProbabilityMeasure κ]
    {φ ψ : Z → ℝ} (hφ : Integrable φ κ) (hψ : Integrable ψ κ) {δ : ℝ}
    (h : ∀ z, |φ z - ψ z| ≤ δ) : |(∫ z, φ z ∂κ) - ∫ z, ψ z ∂κ| ≤ δ := by
  rw [← integral_sub hφ hψ]
  exact mean_bound (Eventually.of_forall h)

lemma bounded_integrable {Z : Type*} [MeasurableSpace Z] {κ : Measure Z} [IsProbabilityMeasure κ]
    {φ : Z → ℝ} (hφ : AEMeasurable φ κ) {M : ℝ} (hM : ∀ z, |φ z| ≤ M) : Integrable φ κ :=
  Integrable.of_bound hφ.aestronglyMeasurable M
    (Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact hM z)

/-- The profile of `SlopeLimit` at the age s. -/
abbrev lineProfile (N : S → Counts) (W : S → Noise) (v s : ℝ) (ω : S) : Profile ℝ :=
  repin (evolveAt (N ω) (W ω) v s 0)

lemma lineProfile_ae (h : BrownianClocks P N W) (v s : ℝ) :
    ∀ᵐ ω ∂P, lineProfile N W v s ω = lineAt v s.toNNReal (N ω,W ω) := by
  filter_upwards [regular_clocks h] with ω hω
  rw [lineProfile,evolveAt_step hω,lineAt_step hω]

lemma lineProfile_joint (h : BrownianClocks P N W) (v T : ℝ) :
    AEMeasurable (fun z : ℝ × S => lineProfile N W v z.1 z.2)
      ((volume.restrict (Icc 0 T)).prod P) :=
  repin_joint (h.1.1.comp measurable_snd) (h.2.1.comp measurable_snd) measurable_const
    measurable_fst (Measure.quasiMeasurePreserving_snd.ae (regular_clocks h)) v

/-- The mean of the test G after a further time t, as a function of the profile. -/
def meanAfter (P : Measure S) (N : S → Counts) (W : S → Noise) (v : ℝ) (t : Time)
    (G : Profile ℝ → ℝ) (p : Profile ℝ) : ℝ := ∫ ω, G (repin (stepAt v t p (N ω,W ω))) ∂P

variable {G : Profile ℝ → ℝ} {M : ℝ}

lemma test_measurable (hG : Continuous G) (v : ℝ) (t : Time) :
    Measurable fun z : Profile ℝ × (Counts × Noise) => G (repin (stepAt v t z.1 z.2)) :=
  hG.measurable.comp (repin_continuous.measurable.comp (stepAt_measurable v t))

lemma meanAfter_continuous (h : BrownianClocks P N W) (v : ℝ) (t : Time) (hG : Continuous G)
    (hM : ∀ p, |G p| ≤ M) : Continuous (meanAfter P N W v t G) := by
  refine continuous_of_dominated (bound := fun _ => M) (fun p => ?_)
    (fun p => Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hM _)
    (integrable_const M) ?_
  · exact ((test_measurable hG v t).comp
      (measurable_const.prodMk (pair_measurable h))).aestronglyMeasurable
  · filter_upwards [regular_clocks h] with ω hω
    exact hG.comp (repin_continuous.comp (stepAt_continuous hω v t))

/-- The window cut changes the mean by an error that does not depend on the profile. -/
lemma meanAfter_cut (h : BrownianClocks P N W) (v : ℝ) (t : Time) (hG : Continuous G)
    (hM : ∀ p, |G p| ≤ M) {J : Finset ℤ} (hJ : ∀ p q, EqOn p q (J : Set ℤ) → G p = G q) :
    ∃ δ : ℕ → ℝ, Tendsto δ atTop (𝓝 0) ∧
      ∀ k p, |meanAfter P N W v t G p - meanAfter P N W v t G (cutTo k p)| ≤ δ k := by
  classical
  let I := insert 0 J
  let R : S → ℕ := fun ω => radiusOf (N ω) t I
  have mR : AEMeasurable R P := by
    refine Finset.aemeasurable_fun_sum _ fun y _ => ?_
    exact aemeasurable_const.add (depth_aemeasurable h.1 t y)
  have mb (k : ℕ) : AEStronglyMeasurable (fun ω => if k < R ω then 2 * M else 0) P :=
    ((measurable_of_countable fun m : ℕ => if k < m then 2 * M else (0 : ℝ)).comp_aemeasurable
      mR).aestronglyMeasurable
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  have bb (k : ℕ) (ω : S) : ‖(if k < R ω then 2 * M else 0 : ℝ)‖ ≤ 2 * M := by
    split_ifs
    · rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    · rw [norm_zero]; positivity
  refine ⟨fun k => ∫ ω, (if k < R ω then 2 * M else 0) ∂P,?_,fun k p => ?_⟩
  · have := tendsto_integral_of_dominated_convergence (μ := P) (f := fun _ => (0 : ℝ))
      (fun _ => 2 * M) mb (integrable_const _) (fun k => Eventually.of_forall (bb k))
      (Eventually.of_forall fun ω => tendsto_nhds_of_eventually_eq (by
        filter_upwards [eventually_ge_atTop (R ω)] with k hk
        exact ite_eq_right (not_lt.2 hk)))
    simpa only [integral_zero] using this
  · have m (q : Profile ℝ) : Integrable (fun ω => G (repin (stepAt v t q (N ω,W ω)))) P :=
      bounded_integrable ((test_measurable hG v t).comp
        (measurable_const.prodMk (pair_measurable h))).aemeasurable fun _ => hM _
    unfold meanAfter
    rw [← integral_sub (m p) (m (cutTo k p)),← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le (Integrable.of_bound (mb k) (2 * M)
      (Eventually.of_forall (bb k))) ?_
    filter_upwards [regular_clocks h,search_event h.1] with ω hω hd
    rw [Real.norm_eq_abs]
    split_ifs with hk
    · have h₁ := abs_le.1 (hM (repin (stepAt v t p (N ω,W ω))))
      have h₂ := abs_le.1 (hM (repin (stepAt v t (cutTo k p) (N ω,W ω))))
      rw [abs_le]
      constructor <;> linarith [h₁.1,h₁.2,h₂.1,h₂.2]
    · refine le_of_eq ?_
      rw [abs_eq_zero,sub_eq_zero]
      refine hJ _ _ fun y hy => ?_
      have e (z : ℤ) (hz : z ∈ I) := stepAt_cut hω hd.2 v (not_lt.1 hk) p hz
      simp only [repin]
      rw [e y (Finset.mem_insert_of_mem hy),e 0 (Finset.mem_insert_self _ _)]

/-- Evolving by t moves the age by t. -/
lemma meanAfter_age (h : BrownianClocks P N W) (v : ℝ) (t : Time) (hG : Continuous G)
    (hM : ∀ p, |G p| ≤ M) {s : ℝ} (hs : 0 ≤ s) :
    ∫ ω, meanAfter P N W v t G (lineProfile N W v s ω) ∂P =
      ∫ ω, G (lineProfile N W v (s+t) ω) ∂P := by
  have r := restart_mean h v s.toNNReal (test_measurable hG v t) fun _ => hM _
  calc _ = ∫ ω, meanAfter P N W v t G (lineAt v s.toNNReal (N ω,W ω)) ∂P :=
        integral_congr_ae ((lineProfile_ae h v s).mono fun ω e => by simp only [e])
    _ = _ := r.symm
    _ = _ := by
        refine integral_congr_ae ?_
        filter_upwards [regular_clocks h] with ω hω
        rw [lineProfile,evolveAt_step hω,lineAt_step hω,Real.toNNReal_add hs t.coe_nonneg,
          Real.toNNReal_coe,pin_restart hω]

/-- A local limit gives the same mean to a local test before and after the evolution. -/
theorem limit_test (h : BrownianClocks P N W) (hl : SlopeLimit P N W v μ) (t : Time)
    (hG : Continuous G) (hM : ∀ p, |G p| ≤ M)
    (hJ : ∃ J : Finset ℤ, ∀ p q, EqOn p q (J : Set ℤ) → G p = G q) :
    ∫ p, meanAfter P N W v t G p ∂μ = ∫ p, G p ∂μ := by
  obtain ⟨hμ,-,T,hT,hTt,lim⟩ := hl
  obtain ⟨J,hJ'⟩ := hJ
  obtain ⟨δ,hδ,cut⟩ := meanAfter_cut h v t hG hM hJ'
  let K := meanAfter P N W v t G
  have Kc : Continuous K := meanAfter_continuous h v t hG hM
  have KM (p : Profile ℝ) : |K p| ≤ M := mean_bound (Eventually.of_forall fun _ => hM _)
  have joint := lineProfile_joint h v
  -- time averages are means under a probability measure
  let A (φ : Profile ℝ → ℝ) (m : ℕ) : ℝ :=
    (∫ s in Icc 0 (T m), ∫ ω, φ (lineProfile N W v s ω) ∂P) / T m
  have avg {φ : Profile ℝ → ℝ} (hφ : Continuous φ) (b : ∀ p, |φ p| ≤ M) (m : ℕ) :
      A φ m = ∫ p, φ p ∂average P (lineProfile N W v) (T m) :=
    (average_integral joint (hT m) hφ.measurable b).2.symm
  have first : Tendsto (A K) atTop (𝓝 (∫ p, K p ∂μ)) := by
    have cc (k : ℕ) : Continuous fun p => K (cutTo k p) := Kc.comp (cutTo_continuous k)
    refine tendsto_of_approx (b := fun k => A fun p => K (cutTo k p))
      (c := fun k => ∫ p, K (cutTo k p) ∂μ) (fun k => ?_) (fun k m => ?_) (fun k => ?_) hδ
    · refine (lim (fun p => K (cutTo k p)) (cc k) ⟨M,fun p => KM _⟩
        ⟨Finset.Icc (-(k:ℤ)) k,fun p q e => ?_⟩).2
      simp only [cutTo_local k p q e]
    · have := average_prob joint (hT m)
      rw [avg Kc KM m,avg (cc k) (fun p => KM _) m]
      exact mean_close (bounded_integrable Kc.measurable.aemeasurable KM)
        (bounded_integrable (cc k).measurable.aemeasurable fun p => KM _) (cut k)
    · exact mean_close (bounded_integrable Kc.measurable.aemeasurable KM)
        (bounded_integrable (cc k).measurable.aemeasurable fun p => KM _) (cut k)
  have last : Tendsto (A G) atTop (𝓝 (∫ p, G p ∂μ)) := (lim G hG ⟨M,hM⟩ ⟨J,hJ'⟩).2
  -- the two averages differ by a shift of the age
  let f : ℝ → ℝ := fun s => ∫ ω, G (lineProfile N W v s ω) ∂P
  have move (m : ℕ) : A K m = (∫ s in Icc 0 (T m), f (s+t)) / T m := by
    simp only [A, K, f]
    rw [setIntegral_congr_fun measurableSet_Icc fun s hs => meanAfter_age h v t hG hM hs.1]
  have small : Tendsto (fun m => A K m - A G m) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun m => ?_)
      ((tendsto_const_nhds (x := 2 * (t : ℝ) * M)).div_atTop hTt)
    rw [Real.norm_eq_abs,move m,← sub_div,abs_div,abs_of_pos (hT m)]
    refine div_le_div_of_nonneg_right (shift_close (hT m).le t.coe_nonneg
      (fun s => mean_bound (Eventually.of_forall fun _ => hM _)) ?_) (hT m).le
    exact (average_integral joint (add_pos_of_pos_of_nonneg (hT m) t.coe_nonneg)
      hG.measurable hM).1
  have := (small.add last).congr fun m => sub_add_cancel _ _
  rw [zero_add] at this
  exact tendsto_nhds_unique first this

/-- The first law in `SlopeInvariant`: a local limit is stationary in space. -/
theorem limit_shift (h : BrownianClocks P N W) (hl : SlopeLimit P N W v μ) (i : ℤ) :
    HasLaw (fun p => repin (Graphical.shift i p)) μ μ := by
  have hμ := hl.1
  have hR : Continuous fun p : Profile ℝ => repin (Graphical.shift i p) :=
    continuous_pi fun j => (continuous_apply _).sub (continuous_apply _)
  have move (s : ℝ) {G : Profile ℝ → ℝ} (hG : Continuous G) :
      ∫ ω, G (repin (Graphical.shift i (lineProfile N W v s ω))) ∂P =
        ∫ ω, G (lineProfile N W v s ω) ∂P := by
    have h' := clocks_shift h i
    have m : Measurable fun x : Counts × Noise => G (lineAt v s.toNNReal x) :=
      hG.measurable.comp (lineAt_measurable v s.toNNReal)
    have e := congrArg (fun κ : Measure (Counts × Noise) => ∫ x, G (lineAt v s.toNNReal x) ∂κ)
      (input_law h' h)
    rw [integral_map (h'.1.1.prodMk h'.2.1).aemeasurable m.aestronglyMeasurable,
      integral_map (pair_measurable h).aemeasurable m.aestronglyMeasurable] at e
    calc _ = ∫ ω, G (lineAt v s.toNNReal (Graphical.shift i (N ω),Graphical.shift i (W ω))) ∂P := by
          refine integral_congr_ae ?_
          filter_upwards [regular_clocks h] with ω hω
          congr 1
          rw [lineProfile,evolveAt_step hω,lineAt_step (hω.shift i)]
          have key (y : ℤ) : stepAt v s.toNNReal 0
              (Graphical.shift i (N ω),Graphical.shift i (W ω)) y =
                stepAt v s.toNNReal 0 (N ω,W ω) (y+i) := by
            have c := reader_const (hω.shift i) (Graphical.shift i fun j : ℤ =>
              (0 : Profile ℝ) j + v * j) (-(v * i)) y s.toNNReal
            rw [reader_shift hω] at c
            have a : (fun j : ℤ => Graphical.shift i (fun j : ℤ => (0 : Profile ℝ) j + v * j) j +
                -(v * i)) = fun j : ℤ => (0 : Profile ℝ) j + v * j := by
              funext j
              simp only [Graphical.shift, Pi.zero_apply]
              push_cast
              ring
            rw [a] at c
            simp only [stepAt]
            rw [c]
            push_cast
            ring
          funext y
          simp only [repin, Graphical.shift, key]
          ring
      _ = _ := e
      _ = _ := integral_congr_ae ((lineProfile_ae h v s).mono fun ω e => by simp only [e])
  refine ⟨hR.measurable.aemeasurable,?_⟩
  have := (Measure.isProbabilityMeasure_map_iff (μ := μ) hR.measurable.aemeasurable).2 inferInstance
  refine law_eq_of_cylinder fun G hG hb ⟨J,hJ⟩ => ?_
  rw [integral_map hR.measurable.aemeasurable hG.aestronglyMeasurable]
  obtain ⟨T,-,-,lim⟩ := hl.2.2
  obtain ⟨M,hM⟩ := hb
  have loc : ∃ J' : Finset ℤ, ∀ p q, EqOn p q (J' : Set ℤ) →
      G (repin (Graphical.shift i p)) = G (repin (Graphical.shift i q)) := by
    refine ⟨insert i (J.image (· + i)),fun p q e => hJ _ _ fun j hj => ?_⟩
    have h₁ : j + i ∈ insert i (J.image (· + i)) :=
      Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hj)
    have h₀ : 0 + i ∈ insert i (J.image (· + i)) := by
      rw [zero_add]; exact Finset.mem_insert_self _ _
    simp only [repin, Graphical.shift]
    rw [e (Finset.mem_coe.2 h₁),e (Finset.mem_coe.2 h₀)]
  refine tendsto_nhds_unique (lim _ (hG.comp hR) ⟨M,fun p => hM _⟩ loc).2
    ((lim G hG ⟨M,hM⟩ ⟨J,hJ⟩).2.congr fun m => ?_)
  congr 1
  exact setIntegral_congr_fun measurableSet_Icc fun s _ => (move s hG).symm

/-- The second law in `SlopeInvariant`: a local limit is invariant under the evolution on
independent clocks and noise. -/
theorem limit_invariant (h : BrownianClocks P N W) (hl : SlopeLimit P N W v μ) (t : ℝ) :
    HasLaw (fun z : Profile ℝ × S => repin (evolveAt (N z.2) (W z.2) v t z.1)) μ (μ.prod P) := by
  have hμ := hl.1
  let Φ : Profile ℝ × S → Profile ℝ := fun z => repin (stepAt v t.toNNReal z.1 (N z.2,W z.2))
  have mΦ : Measurable Φ := repin_continuous.measurable.comp ((stepAt_measurable v t.toNNReal).comp
    (measurable_fst.prodMk ((pair_measurable h).comp measurable_snd)))
  have law : HasLaw Φ μ (μ.prod P) := by
    refine ⟨mΦ.aemeasurable,?_⟩
    have := (Measure.isProbabilityMeasure_map_iff (μ := μ.prod P) mΦ.aemeasurable).2 inferInstance
    refine law_eq_of_cylinder fun G hG hb hJ => ?_
    obtain ⟨M,hM⟩ := hb
    have int : Integrable (fun z => G (Φ z)) (μ.prod P) :=
      bounded_integrable (hG.measurable.comp mΦ).aemeasurable fun _ => hM _
    rw [integral_map mΦ.aemeasurable hG.aestronglyMeasurable,integral_prod _ int]
    exact limit_test h hl t.toNNReal hG hM hJ
  refine law.congr ?_
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae (regular_clocks h)] with z hz
  simp only [Φ]
  rw [evolveAt_step hz]

end Limit

end TetrominoDeposition.Mix.ZeroRays
