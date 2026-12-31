/-
Le Chen. Best paths of consecutive pieces, joined to one path, for the middle part of
L:mix-bins. The slope may change from piece to piece. The displacements and the costs of the
pieces are independent, since each piece starts where the one after it, forward in time, ends.
Book, Chapter 19.
-/
module

public import TetrominoDeposition.Mix.Bins.Picks
public import TetrominoDeposition.Mix.PathCost.Tilted
public import TetrominoDeposition.Shells.Costs.Deviation

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

noncomputable section

namespace TetrominoDeposition.Mix.Bins

open Ages Graphical Cell PathMotion
open Ages (Diagram)
open Cell.PhysicalModulus
open PathCost (pieceRecord pieceRecord_meas)

variable {S : Type*} [MeasurableSpace S]

/-- The sum over all sequences of bins, with a bound for each step. -/
lemma chain_rows (m : ℕ) (f : ℕ → ℤ → ℤ → ℝ≥0∞) (a : ℕ → ℝ≥0∞)
    (hrow : ∀ j (k : ℤ), ∑' (b : ℤ), f j k b ≤ a j) (prev : ℤ) :
    (∑' v : Fin m → ℤ, cprod f m prev v) ≤ ∏ j ∈ Finset.range m, a j := by
  induction m generalizing f a prev with
  | zero =>
    simp only [cprod, Finset.range_zero, Finset.prod_empty]
    exact le_of_eq (tsum_eq_single (L := SummationFilter.unconditional (Fin 0 → ℤ))
      (f := fun _ : Fin 0 → ℤ => (1 : ℝ≥0∞)) (fun i : Fin 0 => i.elim0)
      (fun b hb => (hb (Subsingleton.elim b _)).elim))
  | succ m ih =>
    rw [tsum_finCons]
    have hstep : ∀ (k : ℤ) (w : Fin m → ℤ), cprod f (m + 1) prev (Fin.cons k w) =
        f 0 prev k * cprod (fun j => f (j + 1)) m k w := by
      intro k w
      simp only [cprod, Fin.cons_zero, Fin.cons_succ]
    simp_rw [hstep, ENNReal.tsum_mul_left]
    rw [Finset.prod_range_succ', mul_comm]
    calc _ ≤ ∑' k : ℤ, f 0 prev k * ∏ j ∈ Finset.range m, a (j + 1) :=
          tsum_le_tsum fun k => mul_le_mul' le_rfl
            (ih (fun j => f (j + 1)) (fun j => a (j + 1)) (fun j k' => hrow (j + 1) k') k)
      _ = (∑' k : ℤ, f 0 prev k) * ∏ j ∈ Finset.range m, a (j + 1) := ENNReal.tsum_mul_right
      _ ≤ _ := mul_le_mul' (hrow 0 prev) le_rfl

variable {X : Diagram S} {e h : ℝ}

/-- The records of the pieces are independent. The pieces are numbered backward in time. -/
lemma records_prod (he : 0 ≤ e) (hh : 0 ≤ h) {f : ℕ → Counts × Marks → ℝ≥0∞}
    (hf : ∀ j, Measurable (f j)) (n : ℕ) :
    ∫⁻ ω, ∏ j ∈ Finset.range n, f j (pieceRecord X (e + ((n-1-j : ℕ):ℝ) * h) h ω) ∂X.law =
      ∏ j ∈ Finset.range n, ∫⁻ ω, f j (pieceRecord X (e + ((n-1-j : ℕ):ℝ) * h) h ω) ∂X.law := by
  let ts : ℕ → Time := fun j => X.physical (e + (j:ℝ) * h)
  have hs (j : ℕ) : ts j + X.physical h = ts (j+1) := by
    simp only [ts]
    rw [← X.physical_add (add_nonneg he (mul_nonneg j.cast_nonneg hh)) hh]
    congr 1
    push_cast
    ring
  have hts : Monotone ts := monotone_nat_of_le_succ fun j => by
    rw [← hs j]
    exact le_self_add
  have key := lintegral_prod_slabs_eq X.clocks (fun p => f (n-1-p)) (fun p => hf _) ts
    (X.physical h) hts hs n
  simp only [← hs] at key
  change ∫⁻ ω, ∏ p ∈ Finset.range n, f (n-1-p) (pieceRecord X (e + (p:ℝ) * h) h ω) ∂X.law =
    ∏ p ∈ Finset.range n, ∫⁻ ω, f (n-1-p) (pieceRecord X (e + (p:ℝ) * h) h ω) ∂X.law at key
  have idx : ∀ j ∈ Finset.range n, n - 1 - (n - 1 - j) = j := fun j hj => by
    have := Finset.mem_range.1 hj
    omega
  have e1 (ω : S) : ∏ p ∈ Finset.range n, f (n-1-p) (pieceRecord X (e + (p:ℝ) * h) h ω) =
      ∏ j ∈ Finset.range n, f j (pieceRecord X (e + ((n-1-j : ℕ):ℝ) * h) h ω) := by
    rw [← Finset.prod_range_reflect]
    exact Finset.prod_congr rfl fun j hj => by rw [idx j hj]
  have e2 : ∏ p ∈ Finset.range n, ∫⁻ ω, f (n-1-p) (pieceRecord X (e + (p:ℝ) * h) h ω) ∂X.law =
      ∏ j ∈ Finset.range n,
        ∫⁻ ω, f j (pieceRecord X (e + ((n-1-j : ℕ):ℝ) * h) h ω) ∂X.law := by
    rw [← Finset.prod_range_reflect]
    exact Finset.prod_congr rfl fun j hj => by rw [idx j hj]
  rw [e2] at key
  simpa only [e1] using key

attribute [local irreducible] tiltPick PathCost.pieceRecord

/-- The sites between the pieces, from the output y on, with the slope u j in the piece j. -/
def tiltSites (X : Diagram S) (e h : ℝ) (n : ℕ) (u : ℕ → ℝ) (y : ℤ) (ω : S) : ℕ → ℤ
  | 0 => y
  | j+1 => tiltSites X e h n u y ω j + (tiltPick X h (u j) (tiltSites X e h n u y ω j)
      (pieceRecord X (e + ((n-1-j : ℕ):ℝ) * h) h ω)).2

/-- The pick in the piece j. -/
def blockPick (X : Diagram S) (e h : ℝ) (n : ℕ) (u : ℕ → ℝ) (y : ℤ) (ω : S) (j : ℕ) : ℝ × ℤ :=
  tiltPick X h (u j) (tiltSites X e h n u y ω j) (pieceRecord X (e + ((n-1-j : ℕ):ℝ) * h) h ω)

lemma tiltPick_joint (X : Diagram S) (h u : ℝ) :
    Measurable fun p : ℤ × (Counts × Marks) => tiltPick X h u p.1 p.2 :=
  measurable_from_prod_countable_right fun a => tiltPick_meas X h u a

lemma pickAt_meas (X : Diagram S) (h u e' : ℝ) {g : S → ℤ} (hg : Measurable g) :
    Measurable fun ω => tiltPick X h u (g ω) (pieceRecord X e' h ω) := by
  have h1 : Measurable fun ω => (g ω, pieceRecord X e' h ω) := hg.prodMk (pieceRecord_meas e' h)
  exact (tiltPick_joint X h u).comp h1

lemma tiltSites_meas (X : Diagram S) (e h : ℝ) (n : ℕ) (u : ℕ → ℝ) (y : ℤ) (j : ℕ) :
    Measurable fun ω => tiltSites X e h n u y ω j := by
  induction j with
  | zero => exact measurable_const
  | succ j ih => exact ih.add (pickAt_meas X h (u j) _ ih).snd

lemma blockPick_meas (X : Diagram S) (e h : ℝ) (n : ℕ) (u : ℕ → ℝ) (y : ℤ) (j : ℕ) :
    Measurable fun ω => blockPick X e h n u y ω j :=
  pickAt_meas X h (u j) (e + ((n-1-j : ℕ):ℝ) * h) (tiltSites_meas X e h n u y j)

/-- The weight of a piece whose pick at the output a starts at b. -/
def tiltWeight (X : Diagram S) (h u : ℝ) (φ : ℝ × ℤ → ℝ≥0∞) (a b : ℤ) (R : Counts × Marks) :
    ℝ≥0∞ :=
  if a + (tiltPick X h u a R).2 = b then φ (tiltPick X h u a R) else 0

lemma tiltWeight_meas {φ : ℝ × ℤ → ℝ≥0∞} (hφ : Measurable φ) (u : ℝ) (a b : ℤ) :
    Measurable (tiltWeight X h u φ a b) := by
  have h1 := tiltPick_meas X h u a
  refine Measurable.ite ?_ (hφ.comp h1) measurable_const
  exact (measurable_of_countable fun i : ℤ => a + i).comp h1.snd (measurableSet_singleton b)

lemma tiltWeight_sum (φ : ℝ × ℤ → ℝ≥0∞) (u : ℝ) (a : ℤ) (R : Counts × Marks) :
    ∑' b, tiltWeight X h u φ a b R = φ (tiltPick X h u a R) := by
  simp only [tiltWeight]
  rw [tsum_eq_single (a + (tiltPick X h u a R).2) fun b hb => ite_eq_right fun h => hb h.symm]
  exact ite_eq_left rfl

lemma tiltWeight_row {φ : ℝ × ℤ → ℝ≥0∞} (hφ : Measurable φ) (e' u : ℝ) (a : ℤ) :
    ∑' b, ∫⁻ ω, tiltWeight X h u φ a b (pieceRecord X e' h ω) ∂X.law =
      ∫⁻ ω, φ (tiltPick X h u 0 (pieceRecord X 0 h ω)) ∂X.law := by
  have hm (b : ℤ) : AEMeasurable (fun ω => tiltWeight X h u φ a b (pieceRecord X e' h ω)) X.law :=
    ((tiltWeight_meas hφ u a b).comp (pieceRecord_meas e' h)).aemeasurable
  rw [← lintegral_tsum hm]
  simp only [tiltWeight_sum]
  exact (((tiltPick_law (X := X) e' h u a).trans (tiltPick_law 0 h u 0).symm).comp
    hφ).lintegral_eq

/-- The product over the picks is one term of the sum over all sequences of sites. -/
lemma prod_le_chain (u : ℕ → ℝ) (ψ : ℕ → ℝ × ℤ → ℝ≥0∞) (n : ℕ) (y : ℤ) (ω : S) :
    ∏ j ∈ Finset.range n, ψ j (blockPick X e h n u y ω j) ≤
      ∑' v : Fin n → ℤ, ∏ j ∈ Finset.range n, tiltWeight X h (u j) (ψ j) (pseq y v j) (vfun v j)
        (pieceRecord X (e + ((n-1-j : ℕ):ℝ) * h) h ω) := by
  refine le_trans (le_of_eq ?_) (le_tsum (fun v : Fin n → ℤ => ∏ j ∈ Finset.range n,
    tiltWeight X h (u j) (ψ j) (pseq y v j) (vfun v j)
      (pieceRecord X (e + ((n-1-j : ℕ):ℝ) * h) h ω))
    fun i : Fin n => tiltSites X e h n u y ω (i+1))
  refine Finset.prod_congr rfl fun j hj => ?_
  have h3 (i : ℕ) (hi : i < n) :
      vfun (fun i : Fin n => tiltSites X e h n u y ω (i+1)) i = tiltSites X e h n u y ω (i+1) :=
    vfun_lt _ hi
  have hj := Finset.mem_range.1 hj
  have h4 : pseq y (fun i : Fin n => tiltSites X e h n u y ω (i+1)) j =
      tiltSites X e h n u y ω j := by
    cases j with
    | zero => rfl
    | succ j => rw [pseq_succ, h3 j (by omega)]
  rw [h3 j hj, h4, tiltWeight, ite_eq_left (by rw [tiltSites])]
  rfl

/-- The mean of a product over the pieces is at most the product of the means of one piece. -/
theorem blocks_moment (he : 0 ≤ e) (hh : 0 ≤ h) (u : ℕ → ℝ) {ψ : ℕ → ℝ × ℤ → ℝ≥0∞}
    (hψ : ∀ j, Measurable (ψ j)) (n : ℕ) (y : ℤ) :
    ∫⁻ ω, ∏ j ∈ Finset.range n, ψ j (blockPick X e h n u y ω j) ∂X.law ≤
      ∏ j ∈ Finset.range n, ∫⁻ ω, ψ j (tiltPick X h (u j) 0 (pieceRecord X 0 h ω)) ∂X.law := by
  have hW (v : Fin n → ℤ) : AEMeasurable (fun ω => ∏ j ∈ Finset.range n,
      tiltWeight X h (u j) (ψ j) (pseq y v j) (vfun v j)
        (pieceRecord X (e + ((n-1-j : ℕ):ℝ) * h) h ω)) X.law :=
    (Finset.measurable_prod _ fun j _ =>
      (tiltWeight_meas (hψ j) _ _ _).comp (pieceRecord_meas _ _)).aemeasurable
  refine (lintegral_mono (prod_le_chain u ψ n y)).trans ?_
  rw [lintegral_tsum hW]
  refine le_trans (le_of_eq ?_) (chain_rows n (fun j a b =>
    ∫⁻ ω, tiltWeight X h (u j) (ψ j) a b (pieceRecord X (e + ((n-1-j : ℕ):ℝ) * h) h ω) ∂X.law) _
    (fun j a => (tiltWeight_row (hψ j) _ (u j) a).le) y)
  congr 1
  ext v
  rw [cprod_bridge]
  exact records_prod he hh (f := fun j => tiltWeight X h (u j) (ψ j) (pseq y v j) (vfun v j))
    (fun j => tiltWeight_meas (hψ j) _ _ _) n

/-- The picks form one path. -/
lemma blocks_runs {ω : S} (hn : good (X.N ω)) (hd : exactDepth (X.N ω)) (he : 0 ≤ e)
    (hh : 0 ≤ h) (u : ℕ → ℝ) (n : ℕ) (y : ℤ) : ∃ (cs : List ℤ) (x q : ℤ),
      runs X ω e (e + n * h) cs x y q ∧
      (x:ℝ) - y = ∑ j ∈ Finset.range n, ((blockPick X e h n u y ω j).2 : ℝ) ∧
      pathCost X (n * h) q = ∑ j ∈ Finset.range n, pickCost X h (u j)
        (blockPick X e h n u y ω j) := by
  set s := tiltSites X e h n u y ω with hs
  have hpiece : ∀ j : ℕ, ∃ (cs : List ℤ) (q : ℤ),
      runs X ω (e + ((n-1-j : ℕ):ℝ) * h) (e + ((n-1-j : ℕ):ℝ) * h + h) cs (s (j+1)) (s j) q ∧
      pathCost X h q = pickCost X h (u j) (blockPick X e h n u y ω j) := fun j =>
    tiltPick_runs hn hd (add_nonneg he (mul_nonneg (n-1-j).cast_nonneg hh)) hh (u j) (s j)
  choose l k hl hk using hpiece
  let c : ℕ → ℝ := fun i => e + ((n:ℝ) - i) * h
  have hc : Antitone c := antitone_nat_of_succ_le fun i => by
    simp only [c]
    push_cast
    nlinarith
  obtain ⟨cs, hcs⟩ := PathCost.runs_join (X := X) (ω := ω) hc (s := s) (k := k) n
    fun i hi => ⟨l i, by
      have h1 : ((n-1-i : ℕ):ℝ) = n - (i+1) := by
        rw [Nat.sub_sub, Nat.cast_sub (by omega)]
        push_cast
        ring
      have h2 := hl i
      rw [h1] at h2
      have h3 : c i = e + ((n:ℝ) - (i+1)) * h + h := by simp only [c]; ring
      have h4 : c (i+1) = e + ((n:ℝ) - (i+1)) * h := by simp only [c]; push_cast; ring
      rwa [h3, h4]⟩
  have hc0 : c 0 = e + n * h := by simp only [c, Nat.cast_zero, sub_zero]
  have hcn : c n = e := by simp only [c, sub_self, zero_mul, add_zero]
  rw [hc0, hcn] at hcs
  refine ⟨cs, s n, _, hcs, ?_, ?_⟩
  · have h1 := Finset.sum_range_sub (fun i => (s i : ℝ)) n
    have h0 : s 0 = y := rfl
    rw [h0] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h2 : s (j+1) = s j + (blockPick X e h n u y ω j).2 := rfl
    rw [h2]
    push_cast
    ring
  · have h1 : ∀ m : ℕ, pathCost X (m * h) (∑ i ∈ Finset.range m, k i) =
        ∑ i ∈ Finset.range m, pathCost X h (k i) := by
      intro m
      induction m with
      | zero => simp [pathCost]
      | succ m ih =>
        rw [Finset.sum_range_succ, Finset.sum_range_succ, ← ih]
        unfold pathCost
        push_cast
        ring
    rw [h1 n]
    exact Finset.sum_congr rfl fun j _ => hk j

/-- **The deviation bound** for a function of the picks. The two slopes U i are used in a fixed
order σ. The rate depends only on the common bound of the exponential moments. -/
theorem blocks_deviation {θ A₀ ε : ℝ} (hθ : 0 < θ) (hA : 0 < A₀) (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ (S : Type*) [MeasurableSpace S] (X : Diagram S) (e h : ℝ), 0 ≤ e → 0 ≤ h →
      ∀ (U : Bool → ℝ) (Y : Bool → ℝ × ℤ → ℝ), (∀ i, Measurable (Y i)) →
        (∀ i, let Z := fun ω => Y i (tiltPick X h (U i) 0 (pieceRecord X 0 h ω))
          Integrable (fun ω => Real.exp (θ * |Z ω|)) X.law ∧
            ∫ ω, Real.exp (θ * |Z ω|) ∂X.law ≤ A₀) →
        ∀ (σ : ℕ → Bool) (n : ℕ) (y : ℤ), X.law.real {ω |
          ∑ j ∈ Finset.range n,
              (∫ ω, Y (σ j) (tiltPick X h (U (σ j)) 0 (pieceRecord X 0 h ω)) ∂X.law) + n * ε ≤
            ∑ j ∈ Finset.range n, Y (σ j) (blockPick X e h n (fun j => U (σ j)) y ω j)} ≤
          Real.exp (-(c * n)) := by
  let K := 8 * A₀ / θ ^ 2
  have hK : 0 < K := by positivity
  let t := min (θ / 2) (ε / (2 * K))
  have ht : 0 < t := by positivity
  have ht₁ : t ≤ θ / 2 := min_le_left _ _
  have ht₂ : K * t ≤ ε / 2 := by
    calc K * t ≤ K * (ε / (2 * K)) := mul_le_mul_of_nonneg_left (min_le_right _ _) hK.le
      _ = _ := by field_simp
  refine ⟨t * ε / 2, by positivity, fun S _ X e h he hh U Y hY hZ σ n y => ?_⟩
  let μ : ℕ → ℝ := fun j =>
    ∫ ω, Y (σ j) (tiltPick X h (U (σ j)) 0 (pieceRecord X 0 h ω)) ∂X.law
  let ψ : ℕ → ℝ × ℤ → ℝ≥0∞ := fun j p => ENNReal.ofReal (Real.exp (t * Y (σ j) p))
  have hψ (j : ℕ) : Measurable (ψ j) := ((hY _).const_mul t).exp.ennreal_ofReal
  have one (j : ℕ) : ∫⁻ ω, ψ j (tiltPick X h (U (σ j)) 0 (pieceRecord X 0 h ω)) ∂X.law ≤
      ENNReal.ofReal (Real.exp (t * μ j + K * t ^ 2)) := by
    have mZ : Measurable fun ω => Y (σ j) (tiltPick X h (U (σ j)) 0 (pieceRecord X 0 h ω)) :=
      (hY _).comp ((tiltPick_meas X h _ 0).comp (pieceRecord_meas 0 h))
    obtain ⟨_, h1, h2⟩ := Shells.Costs.mgf_near hθ ht.le ht₁ mZ.aemeasurable
      (hZ (σ j)).1 (hZ (σ j)).2
    simp only [ψ]
    rw [← ofReal_integral_eq_lintegral_ofReal h1 (ae_of_all _ fun _ => (Real.exp_pos _).le)]
    exact ENNReal.ofReal_le_ofReal h2
  have h1 := (blocks_moment (X := X) he hh (fun j => U (σ j)) hψ n y).trans
    (Finset.prod_le_prod fun j _ => one j)
  rw [← ENNReal.ofReal_prod_of_nonneg fun _ _ => (Real.exp_pos _).le, ← Real.exp_sum,
    Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul] at h1
  set T : S → ℝ := fun ω =>
    ∑ j ∈ Finset.range n, Y (σ j) (blockPick X e h n (fun j => U (σ j)) y ω j)
  have h2 (ω : S) : ∏ j ∈ Finset.range n, ψ j (blockPick X e h n (fun j => U (σ j)) y ω j) =
      ENNReal.ofReal (Real.exp (t * T ω)) := by
    simp only [ψ, T]
    rw [← ENNReal.ofReal_prod_of_nonneg fun _ _ => (Real.exp_pos _).le, ← Real.exp_sum,
      Finset.mul_sum]
  simp only [h2] at h1
  set z := ∑ j ∈ Finset.range n, μ j + n * ε
  have mT : Measurable fun ω => ENNReal.ofReal (Real.exp (t * T ω)) :=
    ((Finset.measurable_sum _ fun j _ => (hY _).comp
      (blockPick_meas X e h n _ y j)).const_mul t).exp.ennreal_ofReal
  have h3 := (meas_ge_le_lintegral_div (μ := X.law) mT.aemeasurable
    (ENNReal.ofReal_pos.2 (Real.exp_pos (t * z))).ne' ENNReal.ofReal_ne_top).trans
      (ENNReal.div_le_div_right h1 _)
  rw [← ENNReal.ofReal_div_of_pos (Real.exp_pos _), ← Real.exp_sub] at h3
  refine (measureReal_mono (s₂ := {ω | ENNReal.ofReal (Real.exp (t * z)) ≤
    ENNReal.ofReal (Real.exp (t * T ω))}) fun ω hω => ?_).trans
      ((ENNReal.toReal_le_of_le_ofReal (Real.exp_pos _).le h3).trans (Real.exp_le_exp.2 ?_))
  · exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hω ht.le))
  · have h4 : (n:ℝ) * t * (K * t) ≤ n * t * (ε / 2) :=
      mul_le_mul_of_nonneg_left ht₂ (by positivity)
    simp only [z]
    linarith

end TetrominoDeposition.Mix.Bins
