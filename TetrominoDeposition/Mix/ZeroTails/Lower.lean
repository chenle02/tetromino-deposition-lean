/-
Le Chen. Proof of `ZeroTails`, step 10: the lower tail. Look down from the output for the first
grid cut to which every path has a very low reward. By the upper tail for the path to this cut and
for the remaining past, the whole score is then very low, so such a cut exists with probability at
most 1/2. Just above it a path is not low, and the independent past starts again at its site. The
induction gives an exponential bound, and fine grids give it for the noise itself.
-/
module

public import TetrominoDeposition.Mix.ZeroTails.Mesh

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Mix.ZeroTails

open Graphical ZeroRays ZeroScore

/-- The box of length L that holds z, counted from the moved box of y. -/
lemma box_index {L : ℝ} (hL : 0 < L) (m r z : ℝ) : ∃ l : ℤ,
    (m + r + l * L ≤ z ∧ z ≤ m + r + l * L + L) ∧
      ∀ y, m ≤ y ∧ y ≤ m + L → |(l : ℝ)| * L - L ≤ |z - y - r| := by
  have l₁ : (⌊(z - m - r) / L⌋ : ℝ) * L ≤ z - m - r := by
    rw [← le_div_iff₀ hL]; exact Int.floor_le _
  have l₂ : z - m - r < (⌊(z - m - r) / L⌋ + 1) * L := by
    rw [← div_lt_iff₀ hL]; exact Int.lt_floor_add_one _
  refine ⟨⌊(z - m - r) / L⌋,⟨by linarith,by linarith⟩,fun y hy => ?_⟩
  rcases abs_cases (⌊(z - m - r) / L⌋ : ℝ) with ⟨h,-⟩ | ⟨h,-⟩
  · rw [h]; exact le_trans (by linarith [hy.2]) (le_abs_self _)
  · rw [h]; exact le_trans (by linarith [hy.1]) (neg_le_abs _)

section Events

variable {Ω : Type*} {N : Ω → Counts} {W : Ω → Noise} {g : ℝ → ℝ} {b ν η : ℝ}

/-- Every path from y down to a has reward at most -c. -/
def stuck (g : ℝ → ℝ) (b : ℝ) (N : Ω → Counts) (W : Ω → Noise) (a t : Time) (y : ℤ) (c : ℝ) :
    Set Ω := (⋃ x, reach N W a t y x (level g b a t y x (-c)))ᶜ

lemma stuck_future (a t : Time) (y : ℤ) (c : ℝ) :
    MeasurableSet[Future N W a] (stuck g b N W a t y c) :=
  (MeasurableSet.iUnion fun x => reach_future a t y x _).compl

lemma mem_stuck {ω : Ω} (hω : Fine (N ω) (W ω)) {a t : Time} (hat : a ≤ t) {y : ℤ} {c : ℝ} :
    ω ∈ stuck g b N W a t y c ↔ ∀ x q, Hop (N ω) (W ω) a t y x q → rew g b a t y x q ≤ -c := by
  simp only [stuck, mem_compl_iff, mem_iUnion, mem_reach hω hat, not_exists, not_and]
  exact ⟨fun h x q hx => not_lt.mp fun k => h x q k hx,fun h x q k hx => (h x q hx).not_gt k⟩

/-- Some path from the box [m,m+L] over the whole past has reward above c. -/
def peak (g : ℝ → ℝ) (b : ℝ) (N : Ω → Counts) (W : Ω → Noise) (t : Time) (m L c : ℝ) : Set Ω :=
  ⋃ y : ℤ, ⋃ _ : m ≤ y ∧ (y : ℝ) ≤ m + L, ⋃ x, reach N W 0 t y x (level g b 0 t y x c)

lemma peak_past (t : Time) (m L c : ℝ) : MeasurableSet[Past N W t] (peak g b N W t m L c) :=
  MeasurableSet.iUnion fun y => MeasurableSet.iUnion fun _ => MeasurableSet.iUnion fun x =>
    reach_past bot_le le_rfl y x _

lemma mem_peak {ω : Ω} (hω : Fine (N ω) (W ω)) {t : Time} {m L c : ℝ} :
    ω ∈ peak g b N W t m L c ↔ ∃ y : ℤ, (m ≤ y ∧ (y : ℝ) ≤ m + L) ∧ ∃ x q,
      Hop (N ω) (W ω) 0 t y x q ∧ c < rew g b 0 t y x q := by
  simp only [peak, mem_iUnion, mem_reach hω (show (0 : Time) ≤ t from bot_le), exists_prop]
  refine exists_congr fun y => and_congr_right fun _ => exists_congr fun x =>
    exists_congr fun q => and_comm

end Events

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {W : Ω → Noise} {g : ℝ → ℝ} {b ν η B : ℝ}

/-- **Rare falls.** -/
theorem fall_half (F : Facts g P N W b ν η B) : ∃ K T₀ : ℝ, 0 < K ∧ 1 ≤ T₀ ∧
    ∀ T, T₀ ≤ T → ∀ τ : ℕ → Time, Monotone τ → ∀ j, (τ j : ℝ) ≤ T → ∀ y : ℤ,
      ∑ i ∈ Finset.range j,
        P (first (fun i => stuck g b N W (τ i) (τ j) y (K * scale g P N W b T)) j i) ≤ 1 / 2 := by
  obtain ⟨A,M,T₀,hA,hM,hT₀,up⟩ := upper_tail F
  have hη := F.pos
  have hη1 := F.small
  set S := (boxSum (η / 4)).toReal
  have hS0 : 0 ≤ S := ENNReal.toReal_nonneg
  have hS : boxSum (η / 4) = ENNReal.ofReal S :=
    (ENNReal.ofReal_toReal (boxSum_lt (by linarith)).ne).symm
  set u := A + 2 * S with hu
  set w := A + 8 with hw
  set K₀ := (w / 2 + u + 1) * M + 96 with hK₀
  have hK₀0 : 0 < K₀ := by positivity
  refine ⟨2 * K₀,T₀,by positivity,hT₀,fun T hT τ hτ j hj y => ?_⟩
  have hT1 := hT₀.trans hT
  have hD := F.scale_pos hT1
  set D := scale g P N W b T with hDd
  set L := M * D with hLd
  have hL : 0 < L := by positivity
  let E (i : ℕ) : Set Ω := first (fun i => stuck g b N W (τ i) (τ j) y (2 * K₀ * D)) j i
  let G (i : ℕ) : Set Ω := high g b ν (η / 2) N W L y (w * L) (τ i) (τ j)
  let R (i : ℕ) (l : ℤ) : ℝ := y + ν * ((τ j : ℝ) - τ i) + l * L
  let V (l : ℤ) : ℝ := (u + η / 8 * |(l : ℝ)|) * L
  let Q (i : ℕ) : Set Ω := ⋃ l : ℤ, peak g b N W (τ i) (R i l) L (V l)
  let X : Set Ω := {ω | 96 * D ≤ |centred g b ν 0 (N ω) (W ω) y (τ j)|}
  have mE (i) : MeasurableSet[Future N W (τ i)] (E i) :=
    first_future hτ (fun i => stuck_future _ _ _ _) j i
  have mG (i) : MeasurableSet[Future N W (τ i)] (G i) := high_future _ _ _ _ _
  have dis (i) (hi : i ∈ Finset.range j) (k) (hk : k ∈ Finset.range j) (h : i ≠ k) :
      Disjoint (E i) (E k) :=
    first_disjoint _ (Finset.mem_range.mp hi) (Finset.mem_range.mp hk) h
  have small : P X ≤ ENNReal.ofReal (1 / 8) := by
    refine (F.markov hT1 hj (by simp [hη.le]) y (by positivity)).trans
      (ENNReal.ofReal_le_ofReal ?_)
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have rare : P (over g b ν η N W (τ j) y L (w * L)) ≤ ENNReal.ofReal (1 / 8) := by
    refine (up T hT (τ j) hj y (w * L)).trans (ENNReal.ofReal_le_ofReal ?_)
    change Real.exp (A - w * L / L) ≤ _
    rw [mul_div_cancel_right₀ _ hL.ne', show A - w = -8 by rw [hw]; ring, Real.exp_neg, one_div]
    exact inv_anti₀ (by norm_num) (by linarith [Real.add_one_le_exp (8 : ℝ)])
  have half (i) (hi : i ∈ Finset.range j) : P (Q i) ≤ 1 / 2 := by
    have hi' : (τ i : ℝ) ≤ T :=
      le_trans (NNReal.coe_le_coe.mpr (hτ (Finset.mem_range.mp hi).le)) hj
    calc P (Q i) ≤ ∑' l : ℤ, P (peak g b N W (τ i) (R i l) L (V l)) := measure_iUnion_le _
      _ ≤ ∑' l : ℤ, ENNReal.ofReal (Real.exp (A - u)) *
          ENNReal.ofReal (Real.exp (-(η / 4 / 2 * |(l : ℝ)|))) := by
        refine tsum_le_tsum fun l => ?_
        calc _ ≤ P (over g b ν η N W (τ i) (R i l) L (V l)) := by
              refine measure_mono_ae ?_
              filter_upwards [F.fine] with ω hω h
              obtain ⟨z,hz,x,q,hx,hq⟩ := (mem_peak hω).mp h
              refine ⟨z,hz,0,bot_le,x,q,hx,hq.trans_le ?_⟩
              have := abs_nonneg (ZeroTails.dis ν 0 (τ i) z x)
              nlinarith
          _ ≤ _ := up T hT (τ i) hi' _ _
          _ ≤ _ := by
            rw [← ENNReal.ofReal_mul (by positivity), ← Real.exp_add]
            refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
            change A - V l / L ≤ _
            simp only [V]
            rw [mul_div_cancel_right₀ _ hL.ne']; linarith
      _ = ENNReal.ofReal (Real.exp (A - u) * S) := by
        rw [ENNReal.tsum_mul_left]
        change _ * boxSum (η / 4) = _
        rw [hS, ← ENNReal.ofReal_mul (by positivity)]
      _ ≤ ENNReal.ofReal (1 / 2) := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [show A - u = -(2 * S) by rw [hu]; ring, Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)]
        linarith [Real.add_one_le_exp (2 * S)]
      _ = 1 / 2 := by rw [ENNReal.ofReal_div_of_pos (by norm_num)]; simp
  have low : ∑ i ∈ Finset.range j, P (E i \ G i) ≤ 2 * P X := by
    refine stop_le F.sticky τ (Finset.range j) (R := fun _ (_ : Unit) => univ)
      (B := fun i _ => Q i) (fun i _ => (mE i).diff (mG i))
      (fun i hi k hk h => (dis i hi k hk h).mono sdiff_subset sdiff_subset)
      (fun _ _ _ => MeasurableSet.univ)
      (fun i _ _ => MeasurableSet.iUnion fun l => peak_past _ _ _ _) (fun i hi _ => half i hi)
      (.of_forall fun _ _ _ _ _ => ⟨(),mem_univ _⟩) ?_
    filter_upwards [F.fine] with ω hω i hi hE hX _ _
    have hij := hτ (Finset.mem_range.mp hi).le
    by_contra hQ
    refine hX ?_
    obtain ⟨x,q,hx,e⟩ := centred_path (g := g) (b := b) (ν := ν) (θ := 0) hω.1 (W ω) (τ j) y
    obtain ⟨z,q₁,q₂,hz,hx₂,rfl⟩ := hx.split (bot_le (a := τ i)) hij
    have r₁ := (mem_stuck hω hij).mp hE.1.1 z q₁ hz
    have r₂ : rew g b (τ i) (τ j) y z q₁ + η / 2 * |ZeroTails.dis ν (τ i) (τ j) y z| ≤ w * L := by
      by_contra k
      exact hE.2 ((mem_high hω hij).mpr ⟨y,⟨le_rfl,by linarith⟩,z,q₁,hz,not_le.mp k⟩)
    obtain ⟨l,hl,far⟩ := box_index hL (y : ℝ) (ν * ((τ j : ℝ) - τ i)) z
    have r₃ : rew g b 0 (τ i) z x q₂ ≤ V l := by
      by_contra k
      exact hQ (mem_iUnion.mpr ⟨l,(mem_peak hω).mpr ⟨z,hl,x,q₂,hx₂,not_le.mp k⟩⟩)
    have far : |(l : ℝ)| * L - L ≤ |ZeroTails.dis ν (τ i) (τ j) y z| :=
      far y ⟨le_rfl,by linarith⟩
    rw [rew_add g b 0 (τ i) (τ j) y z x] at e
    have d0 := abs_nonneg (ZeroTails.dis ν (τ i) (τ j) y z)
    have f' := mul_le_mul_of_nonneg_left far (by linarith : 0 ≤ η / 8)
    have d' : 0 ≤ η * |ZeroTails.dis ν (τ i) (τ j) y z| := by positivity
    have l' : η * L ≤ L := mul_le_of_le_one_left hL.le hη1
    have k : K₀ * D = (w / 2 + u + 1) * L + 96 * D := by rw [hK₀, hLd]; ring
    simp only [V] at r₃
    refine le_trans ?_ (neg_le_abs (centred g b ν 0 (N ω) (W ω) y (τ j)))
    rw [e]
    linarith
  have upper : ∑ i ∈ Finset.range j, P (E i ∩ G i) ≤ ENNReal.ofReal (1 / 8) := by
    rw [← measure_biUnion_finset
      (fun i hi k hk h => (dis i hi k hk h).mono inter_subset_left inter_subset_left)
      (fun i _ => (future_le F.sticky _ _ (mE i)).inter (future_le F.sticky _ _ (mG i)))]
    refine (measure_mono_ae ?_).trans rare
    filter_upwards [F.fine] with ω hω h
    obtain ⟨i,hi,h⟩ := mem_iUnion₂.mp h
    have hij := hτ (Finset.mem_range.mp hi).le
    obtain ⟨z,hz,x,q,hx,hq⟩ := (mem_high hω hij).mp h.2
    exact ⟨z,hz,τ i,hij,x,q,hx,hq⟩
  calc _ ≤ ∑ i ∈ Finset.range j, (P (E i ∩ G i) + P (E i \ G i)) :=
        Finset.sum_le_sum fun i _ => measure_le_inter_add_sdiff _ _ _
    _ ≤ ENNReal.ofReal (1 / 8) + 2 * ENNReal.ofReal (1 / 8) := by
      rw [Finset.sum_add_distrib]
      exact add_le_add upper (low.trans (mul_le_mul_right small _))
    _ ≤ ENNReal.ofReal (1 / 2) := by
      rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by norm_num),
        ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
      exact ENNReal.ofReal_le_ofReal (by norm_num)
    _ = 1 / 2 := by rw [ENNReal.ofReal_div_of_pos (by norm_num)]; simp

/-- **The lower tail on a grid.** -/
theorem lower_grid (F : Facts g P N W b ν η B) : ∃ K T₀ : ℝ, 0 < K ∧ 1 ≤ T₀ ∧
    ∀ T, T₀ ≤ T → ∀ (R : ℕ) (τ : ℕ → Time), Monotone τ → τ 0 = 0 →
      (∀ i, (τ (i+1) : ℝ) - τ i ≤ 1) → ∀ j, (τ j : ℝ) ≤ T → ∀ (y : ℤ) (c : ℝ),
        P (low g b ν 0 N W (τ j) y (-c) ∩ tame N W R τ j y) ≤
          ENNReal.ofReal (Real.exp (Real.log 2 * (1 - c / (K * scale g P N W b T)))) := by
  obtain ⟨K,T₀,hK,hT₀,fall⟩ := fall_half F
  set c₁ := 2 + |b| + |g b| with hc₁
  have hc₁0 : 0 < c₁ := by positivity
  refine ⟨K + c₁,T₀,by positivity,hT₀,fun T hT R τ hτ h0 step j => ?_⟩
  have hD := F.scale_pos (hT₀.trans hT)
  set D := scale g P N W b T with hDd
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set β := (K + c₁) * D with hβ
  have hβ0 : 0 < β := by positivity
  have hβ1 : K * D + c₁ ≤ β := by nlinarith
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro hj y c
    rcases le_or_gt c β with hcβ | hcβ
    · refine prob_le_one.trans ?_
      rw [← ENNReal.ofReal_one]
      refine ENNReal.ofReal_le_ofReal (Real.one_le_exp (mul_nonneg hlog.le ?_))
      rw [sub_nonneg, div_le_one hβ0]; exact hcβ
    let E (i : ℕ) : Set Ω := first (fun i => stuck g b N W (τ i) (τ j) y (K * D)) j i
    set U := low g b ν 0 N W (τ j) y (-c) ∩ tame N W R τ j y with hU
    have cover : ∀ᵐ ω ∂P, ω ∈ U → ω ∈ ⋃ i ∈ Finset.range j, E i ∩ U := by
      filter_upwards [F.fine] with ω hω h
      have hl := (mem_low hω).mp h.1
      have s0 : ω ∈ stuck g b N W (τ 0) (τ j) y (K * D) := by
        rw [mem_stuck hω (hτ (Nat.zero_le _)), h0]
        intro x q hx
        have := centred_ge (g := g) (b := b) (ν := ν) (θ := 0) hω.1 hx
        nlinarith
      have hj0 : 0 < j := by
        refine Nat.pos_of_ne_zero ?_
        rintro rfl
        obtain ⟨q,hq⟩ := hop_stay hω.1.1 (W ω) (τ 0) (τ 0) y
        have := (mem_stuck hω le_rfl).mp s0 y q hq
        obtain ⟨-,rfl⟩ := hop_self hq
        simp only [rew, sub_self, mul_zero, zero_mul, add_zero] at this
        nlinarith
      obtain ⟨i,-,hij,hi⟩ := first_exists
        (E := fun i => stuck g b N W (τ i) (τ j) y (K * D)) hj0 s0
      exact mem_iUnion₂.mpr ⟨i,Finset.mem_range.mpr hij,hi,h⟩
    have part (i) (hi : i ∈ Finset.range j) : P (E i ∩ U) ≤
        ENNReal.ofReal (Real.exp (Real.log 2 * (1 - (c - β) / β))) * P (E i) := by
      have hij := Finset.mem_range.mp hi
      have hiT : (τ i : ℝ) ≤ T := (NNReal.coe_le_coe.mpr (hτ hij.le)).trans hj
      refine restart_le F.sticky (τ i) (ι := ℤ)
        (R := fun z => reach N W (τ i) (τ j) y z (level g b (τ i) (τ j) y z (-β)))
        (B := fun z => low g b ν 0 N W (τ i) z (-(c - β)) ∩ tame N W R τ i z)
        (first_future hτ (fun i => stuck_future _ _ _ _) j i) (fun z => reach_future _ _ _ _ _)
        (fun z => (low_past _ _ _).inter (tame_past hτ R i z)) (fun z => ih i hij hiT z _) ?_ ?_
      · filter_upwards [F.fine] with ω hω hE h
        obtain ⟨z',q₁,h₁,hq₁⟩ : ∃ z' q₁, Hop (N ω) (W ω) (τ (i+1)) (τ j) y z' q₁ ∧
            -(K * D) < rew g b (τ (i+1)) (τ j) y z' q₁ := by
          rcases Nat.lt_or_ge (i+1) j with k | k
          · by_contra no
            refine hE.2 (mem_iUnion₂.mpr ⟨i+1,⟨i.lt_succ_self,k⟩,?_⟩)
            refine (mem_stuck hω (hτ hij)).mpr fun x q hx => not_lt.mp fun k => no ⟨x,q,hx,k⟩
          · obtain rfl : i + 1 = j := le_antisymm hij k
            obtain ⟨q,hq⟩ := hop_stay hω.1.1 (W ω) (τ (i+1)) (τ (i+1)) y
            refine ⟨y,q,hq,?_⟩
            obtain ⟨-,rfl⟩ := hop_self hq
            simp only [rew, sub_self, mul_zero, zero_mul, add_zero]
            nlinarith
        obtain ⟨t₁,t₂⟩ := (mem_tame hω hτ).mp h.2
        obtain ⟨cal,z,q₂,h₂,hq₂⟩ := (mem_calm hω (hτ i.le_succ)).mp (t₁ i hij) z'
          (t₂ (i+1) hij z' q₁ h₁)
        refine ⟨z,(mem_reach hω (hτ hij.le)).mpr ⟨q₁ + q₂,?_,h₁.join h₂ (hτ i.le_succ) (hτ hij)⟩⟩
        rw [rew_add g b (τ i) (τ (i+1)) (τ j) y z' z]
        have m₁ : |b * ((z : ℝ) - z')| ≤ |b| := by
          rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (cal z q₂ h₂).1
        have st : (0 : ℝ) ≤ (τ (i+1) : ℝ) - τ i :=
          sub_nonneg.mpr (NNReal.coe_le_coe.mpr (hτ i.le_succ))
        have m₂ : |((τ (i+1) : ℝ) - τ i) * g b| ≤ |g b| := by
          rw [abs_mul, abs_of_nonneg st]; exact mul_le_of_le_one_left (abs_nonneg _) (step i)
        have : -c₁ < rew g b (τ i) (τ (i+1)) z' z q₂ := by
          simp only [rew]
          linarith [(abs_le.mp m₁).1, (abs_le.mp m₂).2]
        linarith
      · filter_upwards [F.fine] with ω hω hE h z hz
        have hij' := hτ hij.le
        obtain ⟨q,hq,hz⟩ := (mem_reach hω hij').mp hz
        refine ⟨(mem_low hω).mpr ?_,tame_next hω hτ hij.le h.2 hz⟩
        have hl := (mem_low hω).mp h.1
        obtain ⟨x,q',hx,e⟩ := centred_path (g := g) (b := b) (ν := ν) (θ := 0) hω.1 (W ω) (τ i) z
        have top := centred_ge (g := g) (b := b) (ν := ν) (θ := 0) hω.1 (hz.join hx bot_le hij')
        rw [rew_add g b 0 (τ i) (τ j) y z x] at top
        rw [e]
        linarith
    calc P U ≤ P (⋃ i ∈ Finset.range j, E i ∩ U) := measure_mono_ae cover
      _ ≤ ∑ i ∈ Finset.range j,
          ENNReal.ofReal (Real.exp (Real.log 2 * (1 - (c - β) / β))) * P (E i) :=
        (measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum part)
      _ ≤ ENNReal.ofReal (Real.exp (Real.log 2 * (1 - (c - β) / β))) * (1 / 2) := by
        rw [← Finset.mul_sum]; exact mul_le_mul_right (fall T hT τ hτ j hj y) _
      _ = _ := by
        rw [show (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (Real.exp (-Real.log 2)) by
          rw [Real.exp_neg, Real.exp_log (by norm_num), ENNReal.ofReal_inv_of_pos (by norm_num)]
          simp, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
        congr 2
        rw [sub_div, div_self hβ0.ne']; ring

/-- **The lower tail.** -/
theorem lower_tail (F : Facts g P N W b ν η B) : ∃ K T₀ : ℝ, 0 < K ∧ 1 ≤ T₀ ∧
    ∀ T, T₀ ≤ T → ∀ s : Time, (s : ℝ) ≤ T → ∀ (y : ℤ) (c : ℝ),
      P {ω | centred g b ν 0 (N ω) (W ω) y s ≤ -c} ≤
        ENNReal.ofReal (Real.exp (Real.log 2 * (1 - c / (K * scale g P N W b T)))) := by
  obtain ⟨K,T₀,hK,hT₀,lo⟩ := lower_grid F
  refine ⟨K,T₀,hK,hT₀,fun T hT s hs y c => ?_⟩
  refine grid_limit (H := held N W s y)
    (E := fun R k => low g b ν 0 N W s y (-c) ∩ tame N W R (grid s k) (cells s k) y)
    (held_mono s y) ?_ (fun R k => ?_) (Real.exp_pos _).le (fun R k => ?_) fun R => ?_
  · filter_upwards [F.fine] with ω hω _ using spread_exists hω.1 (W ω) s y
  · refine (past_le F.sticky _ _ (low_past _ _ _)).inter ?_
    exact past_le F.sticky _ _ (tame_past (grid_mono s k) R (cells s k) y)
  · have := lo T hT R (grid s k) (grid_mono s k) (grid_zero s k) (grid_step_one s k) (cells s k)
      (by rw [grid_last]; exact hs) y c
    rwa [grid_last] at this
  · filter_upwards [F.fine, F.cont] with ω hω cω h
    obtain ⟨δ,hδ,qu⟩ := quiet_exists hω.1.1 cω s R
    obtain ⟨M,hM⟩ := grid_fine s hδ
    exact ⟨M,fun k hk => ⟨(mem_low hω).mpr h.1,tame_of hω qu (hM k hk) h.2⟩⟩

end TetrominoDeposition.Mix.ZeroTails
