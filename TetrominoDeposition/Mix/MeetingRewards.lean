/-
Le Chen. The two gains that serve all sticky fractions. Up to one half the supported proposals
at the sites of the path are enough, and no path is bad. From one half on the sticky proposals
in the waits of the path are enough, and the bad paths are those with short waits. Book,
Chapter 13.
-/
module

public import TetrominoDeposition.Mix.Reward
public import TetrominoDeposition.Mix.CellWaits

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Mix

open Graphical Cell Retention

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B R : Ω → Bits} {α β δ : unitInterval} {r T : Time} {u b : ℝ}
  {i : ℤ} {O : ParentHistory} {p : ParentHistory} {Λ : Finset ℤ} {x : TrialField}

lemma half_mass (hb : β = 0 ∨ (β:ℝ) = 1/2) : (1:ℝ)/2 ≤ bitMass β false := by
  change (1:ℝ)/2 ≤ if false = true then (β:ℝ) else 1 - (β:ℝ)
  rw [ite_eq_right (by decide)]
  rcases hb with rfl|hb
  · norm_num
  · linarith

/-- The two parts of the candidates never launch together. -/
lemma parts_apart (hp : good p.1.1) (K : Bits) (i j : ℤ) (t : Time)
    (ho : ring (maskedHistory p K true).1.1 i t) : ¬ring (maskedHistory p K false).1.1 j t := by
  intro hd
  have hg := (candidates_good hp).1
  have h₁ := (stream_ring hg K true).mp ho
  have h₂ := (stream_ring hg K false).mp hd
  by_cases he : j = i
  · subst he
    exact (show true ≠ false by decide) (h₁.2.symm.trans h₂.2)
  · exact h₂.1.2.ne' (((hg i).2.2.2.2 t h₁.1).2 j he)

lemma last_top (hrt : r ≤ T) (O : ParentHistory) (l : List Slot) : lastVisit O r T l ≤ T := by
  cases l with
  | nil => exact hrt
  | cons z l => exact arrival_horizon _ _ _ _

/-- The tail of a gain read from legs, for almost every second history. -/
lemma reader_tail (h : MarkedClocks α P N B) (hr : Priorities β P N B R) (δ : unitInterval)
    {l : List Leg} {ρ : ℝ} (ho : legOrder r l) (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1)
    (hl : legRate α β ρ l) (hb : 0 ≤ b) (hs : 6*(1+b) ≤ (δ:ℝ) * ρ * legLength l) :
    (P.prod (coinLaw δ)).real
      {z | (legTotal (rightHistory (parentRecord N B R z.1)) z.2 l : ℝ) ≤ b} ≤ 1/4 := by
  refine le_trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_))
    (leg_tail h hr ho hρ hρ' hl δ hb hs)
  have hg : ∀ᵐ z ∂P.prod (coinLaw δ), good (N z.1) :=
    Measure.quasiMeasurePreserving_fst.ae (depth_and_good h.1).2
  filter_upwards [hg] with z hz hw
  have hw' : (legTotal (rightHistory (parentRecord N B R z.1)) z.2 l : ℝ) ≤ b := hw
  rw [rightHistory_eq (D:=parentRecord N B R z.1) hz] at hw'
  exact hw'

lemma stay_tail (h : MarkedClocks α P N B) (hr : Priorities β P N B R)
    (ha : (α:ℝ) ≤ 1/2) (hβ : β = 0 ∨ (β:ℝ) = 1/2) (hrt : r ≤ T) (hb : 0 ≤ b)
    (hs : 24*(1+b) ≤ (δ:ℝ) * ((T:ℝ)-r)) (u : ℝ) (ho : good O.1.1) (i : ℤ) :
    (P.prod (coinLaw δ)).real {z | (legTotal (rightHistory (parentRecord N B R z.1)) z.2
      (stayLegs O r T T (readVisits u r T i O)) : ℝ) ≤ b} ≤ 1/4 := by
  have hv := visits_order ho Subset.rfl (visit_word ho u r T i)
  have ht := last_top hrt O (readVisits u r T i O)
  have hα : (1:ℝ)/2 ≤ bitMass α false := by
    change (1:ℝ)/2 ≤ if false = true then (α:ℝ) else 1 - (α:ℝ)
    rw [ite_eq_right (by decide)]
    linarith
  have hβ' := half_mass hβ
  have hq : (1:ℝ)/4 ≤ bitMass α false * bitMass β false := by nlinarith
  have hl : legRate α β (1/4) (stayLegs O r T T (readVisits u r T i O)) :=
    fun g hg => hq.trans (stayLegs_rate O r T T _ g hg)
  refine reader_tail h hr δ (stayLegs_order hv ht) (by norm_num) (by norm_num) hl hb ?_
  rw [stayLegs_length hv ht,NNReal.coe_sub hrt]
  linarith

lemma path_wait_tail (h : MarkedClocks α P N B) (hr : Priorities β P N B R)
    (ha : (1:ℝ)/2 ≤ α) (hβ : β = 0 ∨ (β:ℝ) = 1/2) (hrT : r ≤ T) (hb : 0 ≤ b)
    (hs : 24*waitScale*(1+b) ≤ (δ:ℝ) * ((T:ℝ)-r)) (u : ℝ) (ho : good O.1.1)
    (hm : allowedMarks α β O) (hO : O ∉ longWalk r T i) :
    (P.prod (coinLaw δ)).real {z | (legTotal (rightHistory (parentRecord N B R z.1)) z.2
      (stickyLegs O r T (readVisits u r T i O)) : ℝ) ≤ b} ≤ 1/4 := by
  have hv := visits_order ho Subset.rfl (visit_word ho u r T i)
  have hw := mul_le_mul_of_nonneg_left (long_wait ho hrT u hO) δ.2.1
  have hW := waitScale_pos
  have h₀ : 0 ≤ (δ:ℝ) * (waits u r T i O : ℝ) := mul_nonneg δ.2.1 (waits u r T i O).2
  have h₁ : 24*(1+b) ≤ (δ:ℝ) * (waits u r T i O : ℝ) := by
    refine le_of_mul_le_mul_left ?_ hW
    linarith
  have h₂ : 6*(1+b) ≤ (δ:ℝ) * ((α:ℝ)/2) * (waits u r T i O : ℝ) := by
    have := mul_le_mul_of_nonneg_right ha h₀
    linarith
  exact reader_tail h hr δ (stickyLegs_order hv) (by linarith) (by linarith [α.2.2])
    (stickyLegs_rate hm hβ r T _) hb h₂

lemma stay_total (hrt : r ≤ T) (h₀ : 0 ∈ Λ) (hp : good p.1.1)
    (hs : boxStop δ u r T p (readBox Λ r T p.1.1) x = 0)
    (hi : ancestor u r T (maskedHistory p (keepMask x) true) i = 0)
    (hv : ∀ z ∈ readVisits u r T i (maskedHistory p (keepMask x) true), z.1 ∈ Λ) :
    lineValue u (maskedHistory p (keepMask x) true) T i +
      (stayGain u r T i (proposalData p x) : ℝ) ≤
      lineValue u (accelerated δ u r T p (readBox Λ r T p.1.1) x) T i := by
  have hd : good (maskedHistory p (keepMask x) false).1.1 := masked_good (p:=p) hp _ _
  have ho : good (maskedHistory p (keepMask x) true).1.1 := masked_good (p:=p) hp _ _
  have he := accept_repeats (p:=p) (x:=x) (u:=u) (δ:=δ)
    ((readBox_spec hp Λ r T _).mpr rfl) hp hs
  have hg := stay_gain he h₀ (parts_apart hp (keepMask x)) ⟨hrt,le_rfl⟩ hi
    (visit_word ho u r T i) hv
  have e : stayGain u r T i (proposalData p x) =
      legTotal (maskedHistory p (keepMask x) false) (compress (keepMask x) false (extraMask x))
        (stayLegs (maskedHistory p (keepMask x) true) r T T
          (readVisits u r T i (maskedHistory p (keepMask x) true))) := by
    unfold stayGain proposalData
    dsimp only
    rw [rightHistory_eq hd]
  rw [e]
  exact hg

lemma sticky_total (hrt : r ≤ T) (hp : good p.1.1)
    (hs : boxStop δ u r T p (readBox Λ r T p.1.1) x = 0)
    (hi : ancestor u r T (maskedHistory p (keepMask x) true) i = 0)
    (hv : ∀ z ∈ readVisits u r T i (maskedHistory p (keepMask x) true), z.1 ∈ Λ) :
    lineValue u (maskedHistory p (keepMask x) true) T i +
      (waitGain u r T i (proposalData p x) : ℝ) ≤
      lineValue u (accelerated δ u r T p (readBox Λ r T p.1.1) x) T i := by
  have hd : good (maskedHistory p (keepMask x) false).1.1 := masked_good (p:=p) hp _ _
  have ho : good (maskedHistory p (keepMask x) true).1.1 := masked_good (p:=p) hp _ _
  have he := accept_repeats (p:=p) (x:=x) (u:=u) (δ:=δ)
    ((readBox_spec hp Λ r T _).mpr rfl) hp hs
  have hg := he.gain ⟨hrt,le_rfl⟩ hi (visit_word ho u r T i) hv
  have e : waitGain u r T i (proposalData p x) =
      legTotal (maskedHistory p (keepMask x) false) (compress (keepMask x) false (extraMask x))
        (stickyLegs (maskedHistory p (keepMask x) true) r T
          (readVisits u r T i (maskedHistory p (keepMask x) true))) := by
    unfold waitGain proposalData
    dsimp only
    rw [rightHistory_eq hd]
  rw [e]
  exact (add_le_add_right (Nat.cast_le.mpr (stickyLegs_total _ _ _ r T _)) _).trans hg

lemma keeps_mark (hrt : r ≤ T) (hp : good p.1.1) (δ : unitInterval) (Λ : Finset ℤ)
    (hi : ancestor u r T (maskedHistory p (keepMask x) true) i = 0) :
    ancestor u r T (accelerated δ u r T p (readBox Λ r T p.1.1) x) i = 0 :=
  ((coupled_clocks (p:=p) ((readBox_spec hp Λ r T _).mpr rfl) hp δ u x).compare
    ⟨hrt,le_rfl⟩ i).2 (Or.inl hi)

theorem stayReward (h : MarkedClocks α P N B) (hr : Priorities β P N B R)
    (ha : (α:ℝ) ≤ 1/2) (hβ : β = 0 ∨ (β:ℝ) = 1/2) (hrt : r ≤ T) (hb : 0 ≤ b)
    (hs : 24*(1+b) ≤ (δ:ℝ) * ((T:ℝ)-r)) (u : ℝ) :
    Reward P N B R α β δ u r T b 0 (stayGain u r T) (fun _ => ∅) where
  gain_meas := stayGain_meas u r T
  bad_meas _ := MeasurableSet.empty
  bad_cost Λ := by simp [markedCost,eventUnit]
  tail _ ho _ i _ _ := stay_tail h hr ha hβ hrt hb hs u ho i
  gain Λ _ h₀ hp _ hs _ hi hv := ⟨keeps_mark hrt hp δ Λ hi,stay_total hrt h₀ hp hs hi hv⟩

theorem stickyReward (h : MarkedClocks α P N B) (hr : Priorities β P N B R)
    (ha : (1:ℝ)/2 ≤ α) (hβ : β = 0 ∨ (β:ℝ) = 1/2) (hrt : 1 ≤ (T:ℝ) - r) (hb : 0 ≤ b)
    (hs : 24*waitScale*(1+b) ≤ (δ:ℝ) * ((T:ℝ)-r)) (u : ℝ) :
    Reward P N B R α β δ u r T b (Real.exp (-(((T:ℝ)-r)/20))) (waitGain u r T)
      (longWalk r T) :=
  have hrT : r ≤ T := NNReal.coe_le_coe.mp (by linarith)
  { gain_meas := waitGain_meas u r T
    bad_meas := longWalk_meas r T
    bad_cost := longWalk_cost h hr ha hrt u
    tail := fun _ ho hm _ _ hO => path_wait_tail h hr ha hβ hrT hb hs u ho hm hO
    gain := fun Λ _ _ hp _ hs _ hi hv =>
      ⟨keeps_mark hrT hp δ Λ hi,sticky_total hrT hp hs hi hv⟩ }

end TetrominoDeposition.Mix
