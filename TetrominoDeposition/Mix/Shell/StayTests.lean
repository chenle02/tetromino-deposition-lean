/-
Le Chen. L:mix-shell, E:mix-58: the test sets for the path that stays. This path collects one
for each launch at its site, so its cost is read from the S marks at one site. Their noise is
controlled at once on all intervals of a shell with integer ends, by the part of L:mix-redraw
for a site that never rings (`still_prob`). The test reads the crop of the shell itself, on
either side of time zero. The path is that of Shells/Variables/Stay. Book, Chapter 19.
-/
module

public import TetrominoDeposition.Mix.Shell.Readers
public import TetrominoDeposition.Mix.BridgeTarget
import TetrominoDeposition.Mix.BridgeNoise
import TetrominoDeposition.Mix.RedrawClosure
import TetrominoDeposition.Mix.SlabTestsProof
import TetrominoDeposition.Shells.Variables.Stay
import Mathlib.Analysis.PSeries

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Function
open scoped NNReal ENNReal

namespace TetrominoDeposition.Mix.Shell

open Ages (Diagram)
open Graphical (Counts Time regular)
open Cell (RecordZ AxisZ stored storeField fieldOf stream)
open Shells (History Layer Endpoints Launch RegularAxis IsLayer Decision time)
open Shells.Variables (Band side span inner outer left right level radius precision restore total
  recolour atSite atSite_finite markAt launch_unique stay_allowed traced_stays)

/-! ### The path that stays -/

section Path

open scoped Classical in
/-- The path that stays at x collects one for each launch there. -/
theorem stay_collects {Y : AxisZ} {a b : Layer} (hx : RegularAxis Y) (ha : IsLayer none a)
    (hb : IsLayer none b) (hab : a ≤ b) (x : ℤ) (F : Finset ℝ)
    (hF : ∀ t ∈ F, time a < t ∧ t < time b ∧ ∃ e, Launch Y t (x,e)) :
    ∃ p, Endpoints Y none a b x x p ∧ p.Confined none {x} ∧ (F.card : ℤ) ≤ p.reward := by
  let J := (atSite_finite hx a b x).toFinset
  let f := fun t => Decision.mk (Shells.after t) (some (x,markAt Y x t)) 0
  let p := History.mk a b x (J.sort.map f)
  have h0 : ∀ c, p.site c = x := by
    intro c
    refine traced_stays _ ?_ _ _
    intro d hd
    obtain ⟨t,_,rfl⟩ := List.mem_map.mp hd
    rfl
  have hm (t : ℝ) : t ∈ J.sort ↔ t ∈ atSite Y a b x := by simp [J]
  have hv : p.Valid Y none := by
    refine ⟨ha,hb,hab,?_,?_,?_⟩
    · apply List.pairwise_map.mpr
      have ht : J.sort.Pairwise (· < ·) := J.sortedLT_sort.pairwise
      exact ht.imp (fun {_ _} h => Shells.Variables.earlier h)
    · intro d hd
      obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hd
      obtain ⟨hl,hu,he⟩ := (hm t).mp ht
      refine ⟨stay_allowed _ _ _,hu,Shells.before t,hl,?_⟩
      rw [h0]
      exact .inl ⟨t,markAt Y x t,Classical.epsilon_spec he,rfl,rfl,rfl⟩
    · intro c d z hc hd hr
      rw [h0] at hr
      rcases hr with ⟨t,e,he,rfl,rfl,rfl⟩|⟨_,h,_⟩|⟨_,h,_⟩
      · have heq : markAt Y x t = e :=
          launch_unique hx (Classical.epsilon_spec (show ∃ e, Launch Y t (x,e) from ⟨_,he⟩)) he
        exact ⟨f t,List.mem_map.mpr ⟨t,(hm t).mpr ⟨hc,hd,e,he⟩,rfl⟩,rfl,
          congrArg (fun e => some (x,e)) heq⟩
      · cases h
      · cases h
  have one (t : ℝ) : (f t).reward = 1 := by
    have h := stay_allowed (Shells.after t) x (markAt Y x t)
    change (0:ℤ) ∈ Graphical.readers (Cell.cell _) at h
    change Graphical.weight (Cell.cell _) 0 0 = 1
    rw [(Cell.cell_data _).2.2 0 h]
    rfl
  have hreward : p.reward = J.card := by
    change ((J.sort.map f).map Decision.reward).sum = _
    rw [List.map_map, show Decision.reward ∘ f = fun _ => (1:ℤ) from funext one]
    simp
  refine ⟨p, ⟨⟨hv,rfl,rfl⟩,rfl,h0 _⟩, fun c _ => h0 c, ?_⟩
  rw [hreward]
  refine Nat.cast_le.2 (Finset.card_le_card fun t ht => ?_)
  obtain ⟨h1, h2, h3⟩ := hF t ht
  exact (Set.Finite.mem_toFinset _).2 ⟨Prod.Lex.le_iff.2 (.inl h1), Prod.Lex.le_iff.2 (.inl h2), h3⟩

/-- A clock has at least as many rings in (s, t] as its increment. -/
lemma rings_between {n : Counts} (hn : regular n) (x : ℤ) (s t : Time) :
    ∃ F : Finset Time, F.card = n x t - n x s ∧
      ∀ r ∈ F, s < r ∧ r ≤ t ∧ Graphical.ring n x r := by
  classical
  have spec {k : ℕ} (hk : k < n x t) := Graphical.arrival_spec hn hk
  refine ⟨(Finset.Ico (n x s) (n x t)).image (Graphical.arrival n x t), ?_, fun r hr => ?_⟩
  · rw [Finset.card_image_of_injOn, Nat.card_Ico]
    intro k hk l hl h
    have h1 := (spec (Finset.mem_Ico.1 hk).2).2
    have h2 := (spec (Finset.mem_Ico.1 hl).2).2
    rw [← h1, ← h2, h]
  · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hr
    obtain ⟨h1, h2⟩ := Finset.mem_Ico.1 hk
    obtain ⟨h3, h4⟩ := spec h2
    have h5 := ((hn x).2.2.2.2 _ h3).1
    refine ⟨not_le.1 fun h => ?_, not_lt.1 fun h => ?_, h3⟩
    · have := (hn x).2.1 h
      omega
    · have := (hn x).2.1.le_leftLim h
      omega

end Path

/-! ### The test -/

universe v
variable {S : Type v} [MeasurableSpace S] (X : Diagram S)

/-- The budget of a path that stays at x in the shell I. -/
def stayBudget (I : Band) (u : ℝ) (x : ℤ) : ℝ :=
  u + 4 * Real.log (2 + span I) + 4 * Real.log (2 + |(x:ℝ)|)

/-- The S noise at x up to the sticky age s in the shell, from the crop. -/
def cropNoise (y : RecordZ) (x : ℤ) (s : Time) : ℝ :=
  X.d * (y (x,false) (X.physical s) : ℝ) - X.drift * s

/-- On each interval of the shell with integer ends the noise at x is near its last value. -/
def stayTest (I : Band) (u : ℝ) : Set RecordZ :=
  {y | ∀ (x : ℤ) (i j q : ℕ), (j:ℝ) ≤ span I → (i:Time) ≤ CountingPath.d q → CountingPath.d q ≤ (j:Time) →
    |cropNoise X y x j - cropNoise X y x (CountingPath.d q)| ≤ 2 * ((j:ℝ) - i) + stayBudget I u x}

lemma cropNoise_meas (x : ℤ) (s : Time) : Measurable fun y => cropNoise X y x s := by
  have : Measurable fun y : RecordZ => (y (x,false) (X.physical s) : ℝ) :=
    (measurable_of_countable (Int.cast : ℤ → ℝ)).comp
      ((measurable_pi_apply _).comp (measurable_pi_apply _))
  exact (this.const_mul _).sub_const _

lemma stayTest_meas (I : Band) (u : ℝ) : MeasurableSet (stayTest X I u) := by
  unfold stayTest
  simp only [ofPred_forall]
  refine MeasurableSet.iInter fun x => MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
    MeasurableSet.iInter fun q => MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ =>
      MeasurableSet.iInter fun _ => ?_
  exact measurableSet_le (continuous_abs.measurable.comp
    ((cropNoise_meas X x _).sub (cropNoise_meas X x _))) measurable_const

lemma span_nat (I : Band) : span I = ((2 ^ level I : ℕ) : ℝ) := by
  simp [Shells.Variables.span, radius]

lemma stayBudget_ge (I : Band) {u : ℝ} (hu : 0 ≤ u) (x : ℤ) : 4 ≤ stayBudget I u x := by
  have h1 : Real.log 2 ≤ Real.log (2 + span I) :=
    Real.log_le_log two_pos (by linarith [span_pos I])
  have h2 : Real.log 2 ≤ Real.log (2 + |(x:ℝ)|) :=
    Real.log_le_log two_pos (by linarith [abs_nonneg (x:ℝ)])
  have := Real.log_two_gt_d9
  unfold stayBudget
  linarith

/-- **E:mix-58** for one field whose crop passes the test. -/
theorem stay_costs {I : Band} {Y : AxisZ} {u : ℝ} (hu : 0 ≤ u)
    (hq : ∀ b, Quiet X (side b Y)) (hr : RegularAxis Y) (h : ageHalf X I Y ∈ stayTest X I u)
    {a b : Layer} (ha : IsLayer none a) (hb : IsLayer none b) (hi : InShell X I a b) (x : ℤ) :
    ∃ p, Endpoints Y none a b x x p ∧ p.Confined none {x} ∧
      historyCost X p ≤ 35 * (ageBetween X a b + stayBudget I u x) := by
  classical
  have hα := X.pos
  have hd : 0 < X.d := Real.sqrt_pos.2 hα
  have hD : 0 ≤ X.drift := mul_nonneg hd.le (div_nonneg (sub_nonneg.2 X.α.2.2) hα.le)
  obtain ⟨i1, i2, i3⟩ := hi
  have hlt : X.α * time a < X.α * time b := mul_lt_mul_of_pos_left i3 hα
  have i0 := inner_nonneg I
  -- the part of the shell between the two layers
  obtain ⟨r, f, r0, hrf, hfs, hh, sgn⟩ : ∃ r f : ℝ, 0 ≤ r ∧ r < f ∧ f ≤ span I ∧
      f - r = ageBetween X a b ∧ ∀ c : ℝ, inner I + r < X.α * c → X.α * c < inner I + f →
        time a < (if I.1 then c else -c) ∧ (if I.1 then c else -c) < time b := by
    unfold ageBetween
    unfold Shells.Variables.left at i1
    unfold Shells.Variables.right at i2
    have ho : outer I = inner I + span I := rfl
    cases hI : I.1
    · simp only [hI, Bool.false_eq_true, ite_false] at i1 i2 ⊢
      refine ⟨-(X.α * time b) - inner I, -(X.α * time a) - inner I, by linarith, by linarith,
        by linarith, by ring, fun c h1 h2 => ⟨?_, ?_⟩⟩ <;>
      · refine lt_of_mul_lt_mul_left ?_ hα.le
        linarith
    · simp only [hI, ite_true] at i1 i2 ⊢
      refine ⟨X.α * time a - inner I, X.α * time b - inner I, by linarith, by linarith,
        by linarith, by ring, fun c h1 h2 => ⟨?_, ?_⟩⟩ <;>
      · refine lt_of_mul_lt_mul_left ?_ hα.le
        linarith
  -- two sampled ages near the two ends
  let δ := 1 / (2 * (X.drift + 1))
  have hδ : 0 < δ := by positivity
  have hδ' : X.drift * (2 * δ) ≤ 1 := by
    have : X.drift * (2 * δ) = X.drift / (X.drift + 1) := by simp only [δ]; field_simp
    rw [this, div_le_one (by linarith)]
    linarith
  obtain ⟨q₁, l1, l2⟩ := CountingPath.sample_between (show r.toNNReal < (min f (r+δ)).toNNReal from
    (Real.toNNReal_lt_toNNReal_iff_of_nonneg r0).2 (lt_min hrf (by linarith)))
  set v := CountingPath.d q₁
  have v1 : r < v := (Real.toNNReal_lt_iff_lt_coe r0).1 l1
  have v2 := Real.lt_toNNReal_iff_coe_lt.1 l2
  obtain ⟨q₂, l3, l4⟩ := CountingPath.sample_between (show (max (v:ℝ) (f-δ)).toNNReal < f.toNNReal from
    (Real.toNNReal_lt_toNNReal_iff_of_nonneg (v.2.trans (le_max_left _ _))).2
      (max_lt (v2.trans_le (min_le_left _ _)) (by linarith)))
  set v' := CountingPath.d q₂
  have v3 := (Real.toNNReal_lt_iff_lt_coe (v.2.trans (le_max_left _ _))).1 l3
  have v4 : (v':ℝ) < f := Real.lt_toNNReal_iff_coe_lt.1 l4
  have v5 : (v:ℝ) < v' := (le_max_left _ _).trans_lt v3
  have v6 : f - δ < v' := (le_max_right _ _).trans_lt v3
  have v7 : (v:ℝ) < r + δ := v2.trans_le (min_le_right _ _)
  -- the launches of the S clock between them
  let y := side I.1 Y
  have ey : y = storeField (fieldOf (total y) (recolour y)) := restore (hq I.1).1
  let n := stream false (total y) (recolour y)
  have hn : regular n := ((Cell.decomposition _ (hq I.1).2.1.1 (recolour y)).2 false).1
  have yn (z : ℤ) (t : Time) : y (z,false) t = (n z t : ℤ) := by rw [ey]; rfl
  let τ (s : Time) : Time := X.physical (inner I + s)
  have eτ (s : Time) : X.α * (τ s : ℝ) = inner I + s := by
    simp only [τ, Diagram.physical]
    rw [Real.coe_toNNReal _ (div_nonneg (add_nonneg i0 s.coe_nonneg) hα.le)]
    field_simp
  obtain ⟨F, cF, hF⟩ := rings_between hn x (τ v) (τ v')
  let g (c : Time) : ℝ := if I.1 then (c:ℝ) else -(c:ℝ)
  have hg : Injective g := fun c c' h => by
    simp only [g] at h
    split at h
    · exact NNReal.coe_injective h
    · exact NNReal.coe_injective (neg_injective h)
  have hab : a ≤ b := Prod.Lex.le_iff.2 (.inl i3)
  obtain ⟨p, hp, hc, hw⟩ := stay_collects hr ha hb hab x (F.image g) fun t ht => by
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 ht
    obtain ⟨h1, h2, h3⟩ := hF c hc
    have k1 : inner I + v < X.α * (c:ℝ) := by
      rw [← eτ]; exact mul_lt_mul_of_pos_left (NNReal.coe_lt_coe.2 h1) hα
    have k2 : X.α * (c:ℝ) ≤ inner I + v' := by
      rw [← eτ]; exact mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.2 h2) hα.le
    obtain ⟨k3, k4⟩ := sgn c (by linarith) (by linarith)
    refine ⟨k3, k4, false, ?_⟩
    have c0 : (0:ℝ) < c := NNReal.coe_pos.2 h3.1
    have en : (fun i t => (y (i,false) t).toNat) = n := by
      funext i t
      rw [yn, Int.toNat_natCast]
    rcases Bool.eq_false_or_eq_true I.1 with hI | hI
    · have eg : g c = c := by simp only [g, hI, ite_true]
      have : Y.1 = y := by simp only [y, hI]; rfl
      rw [eg]
      unfold Launch
      simp only [c0, ite_true, NNReal.abs_eq, Real.toNNReal_coe]
      rw [this, en]
      exact h3
    · have eg : g c = -(c:ℝ) := by simp only [g, hI, Bool.false_eq_true, ite_false]
      have : Y.2 = y := by simp only [y, hI]; rfl
      rw [eg]
      unfold Launch
      simp only [show ¬ (0:ℝ) < -(c:ℝ) by linarith, ite_false, abs_neg, NNReal.abs_eq,
        Real.toNNReal_coe]
      rw [this, en]
      exact h3
  refine ⟨p, hp, hc, ?_⟩
  rw [Finset.card_image_of_injective _ hg, cF] at hw
  -- the noise between them
  have crop (s : Time) (hs : (s:ℝ) ≤ span I) :
      cropNoise X (ageHalf X I Y) x s =
        X.d * ((n x (τ s) : ℝ) - n x (X.physical (inner I))) - X.drift * s := by
    have e1 : X.physical (inner I) + min (X.physical s) (X.physical (span I)) = τ s := by
      rw [min_eq_left (physical_mono X hs), ← physical_add X i0 s.coe_nonneg]
    change X.d * ((y (x,false) (X.physical (inner I) + min (X.physical s) (X.physical (span I))) -
      y (x,false) (X.physical (inner I)) : ℤ) : ℝ) - _ = _
    rw [e1, yn, yn]
    push_cast
    ring
  set i := ⌊(v:ℝ)⌋₊
  set j := ⌈(v':ℝ)⌉₊
  have j1 : (i:ℝ) ≤ v := Nat.floor_le v.2
  have j2 : (v:ℝ) < i + 1 := Nat.lt_floor_add_one _
  have j3 : (v':ℝ) ≤ j := Nat.le_ceil _
  have j4 : (j:ℝ) < v' + 1 := Nat.ceil_lt_add_one v'.2
  have j5 : (j:ℝ) ≤ span I := by
    rw [span_nat] at hfs ⊢
    exact Nat.cast_le.2 (Nat.ceil_le.2 (by linarith))
  have co (m : ℕ) : ((m : Time) : ℝ) = m := NNReal.coe_natCast m
  have t1 := h x i j q₁ j5 (NNReal.coe_le_coe.1 (by rw [co]; exact j1))
    (NNReal.coe_le_coe.1 (by rw [co]; linarith))
  have t2 := h x i j q₂ j5 (NNReal.coe_le_coe.1 (by rw [co]; linarith))
    (NNReal.coe_le_coe.1 (by rw [co]; exact j3))
  have c1 := crop v (by linarith)
  have c2 := crop v' (by linarith)
  change |_ - cropNoise X (ageHalf X I Y) x v| ≤ _ at t1
  change |_ - cropNoise X (ageHalf X I Y) x v'| ≤ _ at t2
  rw [c1] at t1
  rw [c2] at t2
  have t3 := (abs_le.1 t1).1
  have t4 := (abs_le.1 t2).2
  have hw' : (n x (τ v') : ℝ) - n x (τ v) ≤ p.reward := by
    have : ((n x (τ v') : ℤ) - n x (τ v)) ≤ p.reward := by omega
    exact_mod_cast this
  have hw2 := mul_le_mul_of_nonneg_left hw' hd.le
  have hs := Mix.speed_range X
  have hB := stayBudget_ge I hu x
  have hcost : historyCost X p = ageBetween X a b * X.speed 0 -
      (X.d * p.reward - X.drift * ageBetween X a b) := by
    obtain ⟨⟨-, rfl, rfl⟩, -⟩ := hp
    rfl
  rw [hcost, ← hh]
  have e1 : (f - r) * X.speed 0 ≤ (f - r) * 31 :=
    mul_le_mul_of_nonneg_left hs.2 (by linarith)
  have e2 : X.drift * (f - r - (v' - v)) ≤ X.drift * (2 * δ) :=
    mul_le_mul_of_nonneg_left (by linarith) hD
  linarith

/-! ### The tail -/

/-- The constant of the tail of the staying test. It is absolute. -/
def stayConst : ℝ := ∑' x : ℤ, 2 * ((2 + |(x:ℝ)|) ^ 4)⁻¹

lemma stay_summable : Summable fun x : ℤ => 2 * ((2 + |(x:ℝ)|) ^ 4)⁻¹ := by
  refine Summable.mul_left _ ?_
  have h : Summable fun n : ℕ => ((2 + (n:ℝ)) ^ 4)⁻¹ := by
    have h1 := (summable_nat_add_iff 2).2
      (Real.summable_nat_pow_inv.2 (show 1 < 4 by norm_num))
    refine h1.congr fun n => ?_
    push_cast
    rw [add_comm (n:ℝ) 2]
  refine Summable.of_nat_of_neg ?_ ?_ <;>
  · refine h.congr fun n => ?_
    simp

lemma stayConst_nonneg : 0 ≤ stayConst := tsum_nonneg fun _ => by positivity

theorem stay_tail (I : Band) (u : ℝ) :
    (X.law.map (stored X.N X.B)).real {y | ageCrop X I y ∉ stayTest X I u} ≤
      stayConst * Real.exp (-u) := by
  have := X.prob
  have hN := (Bridge.noise_law X).toStickyNoise
  let M := 2 ^ level I
  have hM : span I = (M:ℝ) := span_nat I
  let a₀ : Time := (inner I).toNNReal
  have ha₀ : (a₀:ℝ) = inner I := Real.coe_toNNReal _ (inner_nonneg I)
  let c (x : ℤ) (p : ℕ × ℕ) : ℝ := 2 * ((p.2:ℝ) - p.1) + stayBudget I u x
  let T (x : ℤ) (p : ℕ × ℕ) : Set S := {ω | p.1 ≤ p.2 ∧
    ∃ v ∈ Icc (a₀ + (p.1:Time)) (a₀ + (p.2:Time)),
      c x p < |sNoise X ω x (a₀ + (p.2:Time)) - sNoise X ω x v|}
  let P := Finset.range (M+1) ×ˢ Finset.range (M+1)
  have noise (ω : S) (x : ℤ) (s : Time) (hs : (s:ℝ) ≤ span I) :
      cropNoise X (ageCrop X I (stored X.N X.B ω)) x s =
        sNoise X ω x (a₀ + s) - sNoise X ω x a₀ := by
    have e1 : X.physical (inner I) + min (X.physical s) (X.physical (span I)) =
        X.physical ((a₀ + s : Time) : ℝ) := by
      rw [min_eq_left (physical_mono X hs), ← physical_add X (inner_nonneg I) s.coe_nonneg,
        NNReal.coe_add, ha₀]
    change X.d * (((stream false (X.N ω) (X.B ω) x
      (X.physical (inner I) + min (X.physical s) (X.physical (span I))) : ℕ) : ℤ) -
        ((stream false (X.N ω) (X.B ω) x (X.physical (inner I)) : ℕ) : ℤ) : ℤ) - X.drift * s =
      (X.d * (stream false (X.N ω) (X.B ω) x (X.physical ((a₀ + s : Time) : ℝ)) : ℝ) -
        X.drift * ((a₀ + s : Time) : ℝ)) -
      (X.d * (stream false (X.N ω) (X.B ω) x (X.physical (a₀:ℝ)) : ℝ) - X.drift * (a₀:ℝ))
    rw [e1, ha₀, NNReal.coe_add, ha₀]
    push_cast
    ring
  have sub : stored X.N X.B ⁻¹' {y | ageCrop X I y ∉ stayTest X I u} ⊆ ⋃ x, ⋃ p ∈ P, T x p := by
    intro ω hω
    simp only [mem_preimage, mem_ofPred_eq, stayTest, not_forall, not_le] at hω
    obtain ⟨x, i, j, q, h1, h2, h3, h4⟩ := hω
    have hj : j ≤ M := by rw [hM] at h1; exact_mod_cast h1
    have hij : i ≤ j := by exact_mod_cast h2.trans h3
    have h5 : ((CountingPath.d q : Time) : ℝ) ≤ span I := by
      refine le_trans ?_ h1
      exact_mod_cast NNReal.coe_le_coe.2 h3
    refine mem_iUnion.2 ⟨x, mem_iUnion₂.2 ⟨(i,j), ?_, hij, a₀ + CountingPath.d q,
      ⟨add_le_add_right h2 _, add_le_add_right h3 _⟩, ?_⟩⟩
    · simp only [P, Finset.mem_product, Finset.mem_range]
      omega
    · rw [noise ω x j (by simpa using h1), noise ω x _ h5, sub_sub_sub_cancel_right] at h4
      exact h4
  have one (x : ℤ) (p : ℕ × ℕ) : X.law (T x p) ≤
      ENNReal.ofReal (2 * Real.exp (-stayBudget I u x)) := by
    by_cases hp : p.1 ≤ p.2
    · refine (measure_mono (show T x p ⊆ _ from fun ω h => h.2)).trans ((still_prob hN
        (add_le_add_right (Nat.cast_le.2 hp) a₀) x (c x p)).trans (ENNReal.ofReal_le_ofReal ?_))
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) zero_le_two
      have h1 : (p.1:ℝ) ≤ p.2 := Nat.cast_le.2 hp
      have h2 := Real.exp_one_lt_d9
      simp only [c]
      push_cast
      nlinarith
    · rw [show T x p = ∅ from eq_empty_of_forall_notMem fun ω h => hp h.1, measure_empty]
      exact zero_le
  have weight (x : ℤ) : ((M:ℝ)+1)^2 * (2 * Real.exp (-stayBudget I u x)) ≤
      Real.exp (-u) * (2 * ((2 + |(x:ℝ)|) ^ 4)⁻¹) := by
    have e (z : ℝ) (hz : 0 < z) : Real.exp (-(4 * Real.log z)) = (z^4)⁻¹ := by
      rw [Real.exp_neg, show 4 * Real.log z = ((4:ℕ):ℝ) * Real.log z by norm_num,
        Real.exp_natCast_mul, Real.exp_log hz]
    have x0 := abs_nonneg (x:ℝ)
    have m0 : (0:ℝ) ≤ M := Nat.cast_nonneg _
    have e1 : Real.exp (-stayBudget I u x) =
        Real.exp (-u) * ((2 + (M:ℝ))^4)⁻¹ * ((2 + |(x:ℝ)|)^4)⁻¹ := by
      rw [← e _ (by linarith), ← e _ (by linarith), ← Real.exp_add, ← Real.exp_add, ← hM]
      congr 1
      unfold stayBudget
      ring
    have e2 : ((M:ℝ)+1)^2 * ((2 + (M:ℝ))^4)⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one (by positivity)]
      calc ((M:ℝ)+1)^2 ≤ (2 + (M:ℝ))^2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
        _ ≤ (2 + (M:ℝ))^4 := pow_le_pow_right₀ (by linarith) (by norm_num)
    rw [e1]
    calc _ = (((M:ℝ)+1)^2 * ((2 + (M:ℝ))^4)⁻¹) *
          (Real.exp (-u) * (2 * ((2 + |(x:ℝ)|)^4)⁻¹)) := by ring
      _ ≤ 1 * _ := mul_le_mul_of_nonneg_right e2 (by positivity)
      _ = _ := one_mul _
  have site (x : ℤ) : X.law (⋃ p ∈ P, T x p) ≤
      ENNReal.ofReal (Real.exp (-u) * (2 * ((2 + |(x:ℝ)|) ^ 4)⁻¹)) := by
    refine (measure_biUnion_finset_le P (T x)).trans
      ((Finset.sum_le_sum fun p _ => one x p).trans ?_)
    rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul
      (Nat.cast_nonneg _)]
    refine ENNReal.ofReal_le_ofReal (le_of_eq_of_le ?_ (weight x))
    simp only [P, Finset.card_product, Finset.card_range]
    push_cast
    ring
  have total : X.law (⋃ x, ⋃ p ∈ P, T x p) ≤ ENNReal.ofReal (stayConst * Real.exp (-u)) := by
    refine (measure_iUnion_le _).trans ((tsum_le_tsum site).trans ?_)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) (stay_summable.mul_left _),
      tsum_mul_left, mul_comm]
    exact le_rfl
  have e := map_measureReal_apply (μ := X.law) (Cell.stored_meas X.clocks)
    (s := {y | ageCrop X I y ∉ stayTest X I u}) ((ageCrop_meas X I) (stayTest_meas X I u)).compl
  rw [e]
  exact ENNReal.toReal_le_of_le_ofReal (mul_nonneg stayConst_nonneg (Real.exp_pos _).le)
    ((measure_mono sub).trans total)

end TetrominoDeposition.Mix.Shell
