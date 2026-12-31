/-
Le Chen. Proof of `ZeroTails`, step 9: from the grid to all cuts. Over a short window at most one of
the clocks near the origin rings and the noise is uniformly continuous, so on a fine grid all cells
are calm. The paths from one output are finitely many and stay in a box. The upper tail on the
grid gives the upper tail at all real cuts, for all sizes of the time.
-/
module

public import TetrominoDeposition.Mix.ZeroTails.Upper
public import TetrominoDeposition.Speed.AffineTails.LimitProb

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Mix.ZeroTails

open Graphical ZeroRays ZeroScore

section Paths

variable {n : Counts} {w : Noise}

/-- Over every window in (0,T] shorter than δ, all paths from the sites up to R move at most one
site and have noise at most one. -/
def Quiet (n : Counts) (w : Noise) (T : Time) (R : ℕ) (δ : ℝ) : Prop :=
  ∀ a u : Time, a ≤ u → u ≤ T → (u : ℝ) - a ≤ δ → ∀ z : ℤ, |(z : ℝ)| ≤ R → ∀ x q,
    Hop n w a u z x q → |(x : ℝ) - z| ≤ 1 ∧ |q| ≤ 1

theorem quiet_exists (hn : regular n) (hw : ∀ i, Continuous (w i)) (T : Time) (R : ℕ) :
    ∃ δ > 0, Quiet n w T R δ := by
  let Z : Finset ℤ := Finset.Icc (-(R + 1 : ℤ)) (R + 1)
  let S : Set Time := ⋃ z ∈ Z, {t | t ≤ T ∧ ring n z t}
  have fS : S.Finite := Z.finite_toSet.biUnion fun z _ => (hn z).2.2.2.1 T
  have gap : ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ p ∈ fS.toFinset ×ˢ fS.toFinset,
      p.1 ≠ p.2 → δ < |(p.1 : ℝ) - p.2| := by
    refine (eventually_all_finset _).mpr fun p _ => ?_
    by_cases h : p.1 = p.2
    · exact Eventually.of_forall fun _ k => (k h).elim
    · have : 0 < |(p.1 : ℝ) - p.2| :=
        abs_pos.mpr (sub_ne_zero.mpr fun k => h (NNReal.coe_injective k))
      filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds this)] with δ hδ _ using hδ
  have small : ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ z ∈ Z, ∀ a u : Time, a ≤ u → u ≤ T → (u : ℝ) - a ≤ δ →
      |w z u - w z a| ≤ 1 / 2 := by
    refine (eventually_all_finset _).mpr fun z _ => ?_
    have uc := (isCompact_Icc (a := (0 : Time)) (b := T)).uniformContinuousOn_of_continuous
      (hw z).continuousOn
    obtain ⟨ε,hε,uc⟩ := Metric.uniformContinuousOn_iff.mp uc (1 / 2) (by norm_num)
    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hε)] with δ hδ a u hau hu hd
    refine le_of_lt (uc u ⟨bot_le,hu⟩ a ⟨bot_le,hau.trans hu⟩ ?_)
    rw [NNReal.dist_eq, abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hau))]
    exact hd.trans_lt hδ
  obtain ⟨δ,⟨h₁,h₂⟩,hδ⟩ := ((gap.and small).and self_mem_nhdsWithin).exists
  refine ⟨δ,hδ,fun a u hau hu hd z hz x q ⟨l,h⟩ => ?_⟩
  have hz' : |z| ≤ (R : ℤ) := by exact_mod_cast hz
  rw [abs_le] at hz'
  have inZ : z ∈ Z := Finset.mem_Icc.mpr ⟨by omega,by omega⟩
  cases h with
  | stop _ =>
    refine ⟨by simp,?_⟩
    simp only [topValue, ite_true]
    linarith [h₂ z inZ a u hau hu hd]
  | @step _ _ _ v c rest _ q' hv hit last hc tail =>
    have hv' : a < v ∧ v ≤ u := hv
    have inZ' : z + c ∈ Z := by
      refine Finset.mem_Icc.mpr ?_
      rcases hc with rfl | rfl | rfl <;> constructor <;> omega
    have c1 : |((z + c : ℤ) : ℝ) - z| ≤ 1 := by
      rcases hc with rfl | rfl | rfl <;> simp
    cases tail with
    | stop _ =>
      refine ⟨c1,?_⟩
      have := nhdsLT_neBot_of_exists_lt ⟨a,hv'.1⟩
      have e : leftLim (w (z + c)) v = w (z + c) v :=
        leftLim_eq_of_tendsto (((hw (z + c)).tendsto v).mono_left nhdsWithin_le_nhds)
      have va : (a : ℝ) ≤ v := NNReal.coe_le_coe.mpr hv'.1.le
      have vu : (v : ℝ) ≤ u := NNReal.coe_le_coe.mpr hv'.2
      have k₁ := h₂ z inZ v u hv'.2 hu (by linarith)
      have k₂ := h₂ (z + c) inZ' a v hv'.1.le (hv'.2.trans hu) (by linarith)
      have r : (if c = 0 then (0 : ℝ) else 0) = 0 := by split_ifs <;> rfl
      simp only [topValue, ite_true, Bool.false_eq_true, ite_false, e, r]
      rw [abs_le] at k₁ k₂ ⊢
      constructor <;> linarith [k₁.1, k₁.2, k₂.1, k₂.2]
    | @step _ _ _ v' c' _ _ _ hv₂ hit' _ _ _ =>
      have hv₂' : a < v' ∧ v' < v := hv₂
      have m : v ∈ S := mem_iUnion₂.mpr ⟨z,inZ,hv'.2.trans hu,hit⟩
      have m' : v' ∈ S :=
        mem_iUnion₂.mpr ⟨z + c,inZ',(hv₂'.2.le.trans hv'.2).trans hu,hit'⟩
      have := h₁ (v,v') (by simp [m, m']) hv₂'.2.ne'
      have k₁ : (v' : ℝ) < v := NNReal.coe_lt_coe.mpr hv₂'.2
      have k₂ : (a : ℝ) < v' := NNReal.coe_lt_coe.mpr hv₂'.1
      have k₃ : (v : ℝ) ≤ u := NNReal.coe_le_coe.mpr hv'.2
      dsimp only at this
      rw [abs_of_pos (by linarith)] at this
      linarith

/-- All paths from one output stay in a box. -/
theorem spread_exists (hn : good n) (w : Noise) (s : Time) (y : ℤ) : ∃ R : ℕ,
    ∀ a ≤ s, ∀ x q, Hop n w a s y x q → |(x : ℝ)| ≤ R := by
  have fin := (best_greatest hn w 0 y 0 s).1
  obtain ⟨K,hK⟩ := (fin.image fun p => p.1.length).bddAbove
  obtain ⟨R,hR⟩ := exists_nat_ge (|(y : ℝ)| + K)
  refine ⟨R,fun a ha x q ⟨l,h⟩ => ?_⟩
  obtain ⟨q',m,h'⟩ := hop_stay hn.1 w 0 a x
  have j := h.join (show before true a s from ha) (bot_le (a := a)) h'
  have len : (l ++ m).length ≤ K := hK ⟨(l ++ m,_,_),j,rfl⟩
  rw [List.length_append] at len
  have d := h.reach
  have : (l.length : ℝ) ≤ K := by exact_mod_cast (Nat.le_add_right _ _).trans len
  have t := abs_sub_abs_le_abs_sub (x : ℝ) y
  linarith

end Paths

/-- The grid with k(m) = m + ⌈s⌉ + 1 cells of equal length in [0,s]. -/
def cells (s : Time) (m : ℕ) : ℕ := m + ⌈(s : ℝ)⌉₊ + 1

def grid (s : Time) (m k : ℕ) : Time := min (k * (s / cells s m)) s

lemma cells_pos (s : Time) (m : ℕ) : (0 : ℝ) < cells s m := by simp only [cells]; positivity

lemma grid_mono (s : Time) (m : ℕ) : Monotone (grid s m) := fun _ _ h =>
  min_le_min_right _ (mul_le_mul_left (Nat.cast_le.mpr h) _)

lemma grid_zero (s : Time) (m : ℕ) : grid s m 0 = 0 := by simp [grid]

lemma grid_last (s : Time) (m : ℕ) : grid s m (cells s m) = s := by
  have : (cells s m : ℝ≥0) ≠ 0 := by simp [cells]
  rw [grid, mul_div_cancel₀ _ this, min_self]

lemma grid_step (s : Time) (m k : ℕ) :
    (grid s m (k+1) : ℝ) - grid s m k ≤ s / cells s m := by
  have h : (0 : ℝ) ≤ s / cells s m := div_nonneg s.coe_nonneg (cells_pos s m).le
  simp only [grid, NNReal.coe_min, NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_div,
    Nat.cast_add, Nat.cast_one, NNReal.coe_add, NNReal.coe_one]
  rcases min_cases ((k : ℝ) * (s / cells s m)) s with ⟨e,_⟩ | ⟨e,_⟩
  · rw [e]; refine (sub_le_sub_right (min_le_left _ _) _).trans ?_; linarith
  · rw [e]; refine (sub_le_sub_right (min_le_right _ _) _).trans ?_; linarith

lemma grid_top (s : Time) (m : ℕ) : (s : ℝ) / cells s m ≤ 1 := by
  refine (div_le_one (cells_pos s m)).mpr ?_
  refine (Nat.le_ceil _).trans ?_
  simp only [cells]; push_cast
  linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]

lemma grid_step_one (s : Time) (m k : ℕ) : (grid s m (k+1) : ℝ) - grid s m k ≤ 1 :=
  (grid_step s m k).trans (grid_top s m)

lemma grid_fine (s : Time) {δ : ℝ} (hδ : 0 < δ) : ∃ M, ∀ m ≥ M, (s : ℝ) / cells s m ≤ δ := by
  obtain ⟨M,hM⟩ := exists_nat_ge ((s : ℝ) / δ)
  refine ⟨M,fun m hm => ?_⟩
  rw [div_le_comm₀ (cells_pos s m) hδ]
  refine hM.trans ?_
  simp only [cells]
  exact_mod_cast (by omega : M ≤ m + ⌈(s : ℝ)⌉₊ + 1)

/-- Every cut has a grid cut above it in the same cell. -/
lemma grid_above {s a : Time} (ha : a ≤ s) (m : ℕ) :
    ∃ k ≤ cells s m, a ≤ grid s m k ∧ (grid s m k : ℝ) - a ≤ s / cells s m := by
  classical
  have ex : ∃ k, a ≤ grid s m k := ⟨cells s m,by rw [grid_last]; exact ha⟩
  refine ⟨Nat.find ex,Nat.find_min' ex (by rw [grid_last]; exact ha),Nat.find_spec ex,?_⟩
  rcases h : Nat.find ex with _ | k
  · rw [grid_zero, NNReal.coe_zero]
    have : (0 : ℝ) ≤ s / cells s m := div_nonneg s.coe_nonneg (cells_pos s m).le
    linarith [a.coe_nonneg]
  · have : ¬ a ≤ grid s m k := Nat.find_min ex (by omega)
    have := NNReal.coe_lt_coe.mpr (not_le.mp this)
    linarith [grid_step s m k]

variable {Ω : Type*} {N : Ω → Counts} {W : Ω → Noise} {g : ℝ → ℝ} {b ν η : ℝ}

/-- On a quiet grid with bounded paths the output is tame. -/
lemma tame_of {ω : Ω} (hω : Fine (N ω) (W ω)) {s : Time} {R m : ℕ} {δ : ℝ}
    (q : Quiet (N ω) (W ω) s R δ) (hm : (s : ℝ) / cells s m ≤ δ) {y : ℤ}
    (hR : ∀ a ≤ s, ∀ x q, Hop (N ω) (W ω) a s y x q → |(x : ℝ)| ≤ R) :
    ω ∈ tame N W R (grid s m) (cells s m) y := by
  refine (mem_tame hω (grid_mono s m)).mpr ⟨fun k _ => ?_,fun k _ x q h => ?_⟩
  · have hk := grid_mono s m k.le_succ
    refine (mem_calm hω hk).mpr fun z hz => ?_
    have q := q _ _ hk (min_le_right _ _) ((grid_step s m k).trans hm) z hz
    refine ⟨fun x p h => ⟨(q x p h).1,(le_abs_self _).trans (q x p h).2⟩,?_⟩
    obtain ⟨p,h⟩ := hop_stay hω.1.1 (W ω) (grid s m k) (grid s m (k+1)) z
    exact ⟨z,p,h,by linarith [(abs_le.mp (q z p h).2).1]⟩
  · rw [grid_last] at h
    exact hR _ (min_le_right _ _) x q h

variable [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ}

omit [IsProbabilityMeasure P] in
/-- The paths of the noise are continuous. -/
lemma Facts.cont (F : Facts g P N W b ν η B) : ∀ᵐ ω ∂P, ∀ i, Continuous (W ω i) :=
  ae_all_iff.mpr fun i => (F.clocks.2.2.2.2 i).cont

/-- **From grids to all cuts.** An event that almost surely, once its paths stay in a box of size R,
lies in the events E m for all fine grids has the bound of the E m. -/
theorem grid_limit {D : Set Ω} {H : ℕ → Set Ω} (hH : Monotone H)
    (hD : ∀ᵐ ω ∂P, ω ∈ D → ∃ R, ω ∈ H R) {E : ℕ → ℕ → Set Ω}
    (mE : ∀ R m, MeasurableSet (E R m)) {c : ℝ} (hc : 0 ≤ c)
    (hE : ∀ R m, P (E R m) ≤ ENNReal.ofReal c)
    (h : ∀ R, ∀ᵐ ω ∂P, ω ∈ D ∩ H R → ∃ M, ∀ m ≥ M, ω ∈ E R m) : P D ≤ ENNReal.ofReal c := by
  have part (R : ℕ) : P (D ∩ H R) ≤ ENNReal.ofReal c := by
    have := Speed.AffineTails.prob_le_of_ae_eventually P (E := D ∩ H R) (mE R) (B := c)
      (fun m => ENNReal.toReal_le_of_le_ofReal hc (hE R m)) (h R)
    rw [measureReal_def] at this
    exact (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) hc).mpr this
  calc P D ≤ P (⋃ R, D ∩ H R) := measure_mono_ae (by
        filter_upwards [hD] with ω hω h
        obtain ⟨R,hR⟩ := hω h
        exact mem_iUnion.mpr ⟨R,h,hR⟩)
    _ = ⨆ R, P (D ∩ H R) := Monotone.measure_iUnion fun R R' h => inter_subset_inter_right _ (hH h)
    _ ≤ _ := iSup_le part

/-- All paths from y stay in [-R,R]. -/
def held (N : Ω → Counts) (W : Ω → Noise) (s : Time) (y : ℤ) (R : ℕ) : Set Ω :=
  {ω | ∀ a ≤ s, ∀ x q, Hop (N ω) (W ω) a s y x q → |(x : ℝ)| ≤ R}

omit [MeasurableSpace Ω] in
lemma held_mono (s : Time) (y : ℤ) : Monotone (held N W s y) := fun _ _ h _ hω a ha x q hx =>
  (hω a ha x q hx).trans (Nat.cast_le.mpr h)

/-- Some path from the box [m,m+L] has reward plus η/2 |d| above c, at any real cut. -/
def over (g : ℝ → ℝ) (b ν η : ℝ) (N : Ω → Counts) (W : Ω → Noise) (s : Time) (m L c : ℝ) : Set Ω :=
  {ω | ∃ y : ℤ, (m ≤ y ∧ (y : ℝ) ≤ m + L) ∧ ∃ a ≤ s, ∃ x q, Hop (N ω) (W ω) a s y x q ∧
    c < rew g b a s y x q + η / 2 * |dis ν a s y x|}

/-- **The upper tail.** -/
theorem upper_tail (F : Facts g P N W b ν η B) : ∃ A M T₀ : ℝ, 0 ≤ A ∧ 24 ≤ M ∧ 1 ≤ T₀ ∧
    ∀ T, T₀ ≤ T → ∀ s : Time, (s : ℝ) ≤ T → ∀ m c : ℝ,
      let L := M * scale g P N W b T
      P (over g b ν η N W s m L c) ≤ ENNReal.ofReal (Real.exp (A - c / L)) := by
  obtain ⟨A,M,T₀,hA,hM,hT₀,up⟩ := upper_grid F
  set c₀ := 2 + |b| + |g b| + |ν| with hc₀
  have hc₀0 : 0 ≤ c₀ := by positivity
  refine ⟨A + c₀,M,T₀,by linarith,hM,hT₀,fun T hT s hs m c => ?_⟩
  intro L
  have hD := F.scale_pos (hT₀.trans hT)
  have hL1 : 1 ≤ L := one_le_mul_of_one_le_of_one_le (by linarith) hD
  have hη := F.pos
  let H (R : ℕ) : Set Ω := ⋂ y : ℤ, ⋂ _ : m ≤ y ∧ (y : ℝ) ≤ m + L, held N W s y R
  refine grid_limit (H := H)
    (E := fun R k => tall g b ν η N W R (grid s k) L (cells s k) m (c - c₀))
    (fun R R' h => iInter₂_mono fun y _ => held_mono s y h) ?_ (fun R k => ?_) (Real.exp_pos _).le
    (fun R k => ?_) fun R => ?_
  · filter_upwards [F.fine] with ω hω _
    have fin : {y : ℤ | m ≤ y ∧ (y : ℝ) ≤ m + L}.Finite :=
      (finite_Icc ⌈m⌉ ⌊m + L⌋).subset fun y hy => ⟨Int.ceil_le.mpr hy.1,Int.le_floor.mpr hy.2⟩
    choose r hr using fun y => spread_exists hω.1 (W ω) s y
    obtain ⟨R,hR⟩ := (fin.image r).bddAbove
    exact ⟨R,mem_iInter₂.mpr fun y hy => held_mono s y (hR (mem_image_of_mem r hy)) (hr y)⟩
  · exact past_le F.sticky _ _ (tall_past (grid_mono s k) R L (cells s k) m _)
  · refine (up T hT R (grid s k) (grid_mono s k) (grid_step_one s k) (cells s k)
      (by rw [grid_last]; exact hs) m (c - c₀)).trans ?_
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
    have : c₀ / L ≤ c₀ := div_le_self hc₀0 hL1
    change A - (c - c₀) / L ≤ A + c₀ - c / L
    rw [sub_div]; linarith
  · filter_upwards [F.fine, F.cont] with ω hω cω h
    obtain ⟨⟨y,hy,a,ha,x,q,hx,hq⟩,hR⟩ := h
    have hR := mem_iInter₂.mp hR y hy
    obtain ⟨δ,hδ,qu⟩ := quiet_exists hω.1.1 cω s R
    obtain ⟨K,hK⟩ := grid_fine s hδ
    refine ⟨K,fun k hk => ?_⟩
    have fine := hK k hk
    obtain ⟨i,hi,h₁,h₂⟩ := grid_above ha k
    have his : grid s k i ≤ s := min_le_right _ _
    obtain ⟨z,q₁,q₂,hz,hx₂,rfl⟩ := hx.split h₁ his
    obtain ⟨c₁,c₂⟩ := qu a _ h₁ his (h₂.trans fine) z (hR _ his z q₁ hz) x q₂ hx₂
    have cell := cell_change (g := g) (b := b) (ν := ν) (η := η / 2) (by linarith [F.small]) h₁
      (h₂.trans (grid_top s k)) c₁ ((le_abs_self _).trans c₂)
    refine (mem_tall hω (grid_mono s k)).mpr ⟨y,hy,tame_of hω qu fine hR,i,hi,z,q₁,?_⟩
    rw [grid_last]
    refine ⟨hz,?_⟩
    rw [rew_add g b a (grid s k i) s y z x, dis_add ν a (grid s k i) s y z x] at hq
    have tri := abs_add_le (dis ν (grid s k i) s y z) (dis ν a (grid s k i) z x)
    have t' := mul_le_mul_of_nonneg_left tri (by linarith : 0 ≤ η / 2)
    rw [← hc₀] at cell
    linarith

end TetrominoDeposition.Mix.ZeroTails
