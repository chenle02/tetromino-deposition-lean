/-
Le Chen. D. Combine all failed tests at one site. Adapted from
Cell/SiteRedrawClosure.siteRedraw_of_range. The test reference time r can be any point up to
h^Q above t−age. There is no restriction on t−age itself.
-/
module

public import TetrominoDeposition.Sh.Spatial.CountLevels
public import TetrominoDeposition.Sh.Redraw.Range
public import TetrominoDeposition.Cell.SiteRedrawClosure

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false
open Function Set Filter MeasureTheory
open scoped Classical ENNReal

namespace TetrominoDeposition.Sh.AnchorMoment

open Graphical
open Contacts (continuation)
open AnchorTest (band)
open Cell (ClockField Tag Bits fieldOf clocksOf field_paths region)
open Cell.SpatialTest Cell.BoxRedraw Cell.Competition
open Cell.Redraw (prefixAt)

universe u

open Cell (clocks_meas)
open Cell.Redraw (TestList failed)
open Cell.FixedCount (budget charge)

lemma weight_mono {n : Counts} {h a : ℝ} {t r : Time} {d j : ℕ} {i : ℤ}
    (hp : PathMaxima) (hs : ScoreMaxima) (hn : good n) (ha : h ≤ a) :
    witnessWeight t r h d j i (fieldOf n full) ≤ witnessWeight t r a d j i (fieldOf n full) := by
  rw [weight_eq hp hs hn,weight_eq hp hs hn]
  by_cases H : ∃ k ∈ sites n t r h, |i-k| ≤ (d:ℤ)
  · have H' : ∃ k ∈ sites n t r a, |i-k| ≤ (d:ℤ) := by
      obtain ⟨k,hk,hi⟩ := H
      exact ⟨k,sites_mono n t r ha hk,hi⟩
    simp only [indicator,mem_ofPred_eq,H,H',ite_true]
    exact pow_le_pow_left (add_le_add (Nat.cast_le.mpr (count_mono hp hn t r ha)) le_rfl) _
  · simp only [indicator,mem_ofPred_eq,H,ite_false]
    exact bot_le

theorem failures (hp : PathMaxima) (hs : ScoreMaxima) (hR : Redraw.SquareRange.{u}) :
    ∀ om : ℝ, 0 < om → om < 1 → ∀ c₀ K c Q : ℝ, 0 < c₀ → 1 ≤ K → 0 < c → 1 ≤ Q →
    ∃ A D c' : ℝ, 1 ≤ A ∧ 1 ≤ D ∧ 0 < c' ∧
    ∀ (Ω : Type u) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (N : Ω → Counts), MarkedClocks 1 μ N (fun _ => full) →
      ∀ (t age r : Time) (i : ℤ) (h : ℝ), 1 ≤ h → (r:ℝ) - (t-age:Time) ≤ h^Q →
      ∀ (lev : ℕ → ℕ) (u : ℕ → Time) (z : ℕ → ℤ) (F : ℕ → Set ClockField),
        TestList μ N (fun _ => full) r i om c₀ K c h lev u z (fun _ => univ) F →
        let m := fun l : ℕ => budget A ((2:ℝ)^l)
        ∃ S : (l : ℕ) → Fin (m l) → Set Ω,
          (∀ l q, NullMeasurableSet (S l q) μ) ∧
          (∀ᵐ w ∂μ, (i ∈ sites (N w) t age h ∧ fieldOf (N w) full ∈ failed r (fun _ => univ) F) ↔
            ∃ l, h ≤ D * 2^l ∧ ∃ q, w ∈ S l q) ∧
          ∀ j l : ℕ, h ≤ D * 2^l → ∀ q,
            charge μ (S l q) (fun w => count (N w) t age h) 0 j ≤
              ENNReal.ofReal (A * Real.exp (-(c' * ((2:ℝ)^l)^(1-om)))) *
                byWitness μ N t age j (D*2^l) (m l) i := by
  intro om hom hom1 c₀ K c Q hc₀ hK hc hQ
  obtain ⟨Cr,cr,hCr,hcr,hRange⟩ := hR om hom hom1
  obtain ⟨C₃,c₃,hC₃,hc₃,hlev⟩ := site_level_chance hom hom1 hK hCr hcr
  have hC₄ : 0 < max C₃ K := lt_max_of_lt_left hC₃
  have hc₄ : 0 < min c₃ c := lt_min hc₃ hc
  have hc₀' : 0 < 1/c₀ := one_div_pos.2 hc₀
  have hD : 1 ≤ 1/c₀ + 2540*K := by linarith
  set D := 1/c₀ + 2540*K with hDdef
  have hP : 0 ≤ 450 * K * (K + 512 * D^Q) := by positivity
  let A : ℝ := 1 + 2 * max C₃ K + 2*K + 450 * K * (K + 512 * D^Q) + Q
  have hA : A = 1 + 2 * max C₃ K + 2*K + 450 * K * (K + 512 * D^Q) + Q := rfl
  refine ⟨A,D,min c₃ c,by linarith,hD,hc₄,?_⟩
  intro Ω _ μ _ N hm t age r i h hh hrs lev u z F hTL m
  let M : Ω → Bits := fun _ => full
  let s := t-age
  let U := fun x w => sites (N w) t age x
  let Z := fun x w => count (N w) t age x
  obtain ⟨hk,hcount⟩ := hTL
  have hH : 0 ≤ h^Q := Real.rpow_nonneg (by linarith) _
  have hρ : ∀ k, 1 ≤ K * 2^(lev k) :=
    fun k => one_le_mul_of_one_le_of_one_le hK (one_le_pow₀ one_le_two)
  have htop : ∀ k, ((r - u k : Time) : ℝ) - s ≤ h^Q := by
    intro k
    have : ((r - u k : Time) : ℝ) ≤ r := NNReal.coe_le_coe.2 tsub_le_self
    linarith
  choose m₀ hm₁ hm₂ using fun k => reach_level (hρ k) hH
  choose Φ hΦ0 hΦm hΦp hmain using fun k =>
    count_levels hp hs hm hRange (t := t) (age := age) (r := r-u k) i h (i + z k) (hρ k)
      (m₀ k) ((htop k).trans (hm₁ k)) (hk k).2.2.1
  -- the chance of each level
  have cmp : ∀ (C' c' X : ℝ), C' ≤ max C₃ K → min c₃ c ≤ c' → 0 ≤ X →
      C' * Real.exp (-(c' * X)) ≤ max C₃ K * Real.exp (-(min c₃ c * X)) := by
    intro C' c' X h₁ h₂ hX
    have h₃ : Real.exp (-(c' * X)) ≤ Real.exp (-(min c₃ c * X)) :=
      Real.exp_le_exp.2 (by nlinarith)
    exact mul_le_mul h₁ h₃ (Real.exp_pos _).le hC₄.le
  have pJ : ∀ k J, μ {w | clocksOf N M w ∈ Φ k J} ≤
      ENNReal.ofReal (max C₃ K * Real.exp (-(min c₃ c * lvX om (lev k + 9*J)))) := by
    intro k J
    cases J with
    | zero =>
      rw [hΦ0, Nat.mul_zero, Nat.add_zero]
      have := lvX_one hom1 (lev k)
      exact (hk k).2.2.2.trans (ENNReal.ofReal_le_ofReal
        (cmp K c (lvX om (lev k)) (le_max_right _ _) (min_le_right _ _) (by linarith)))
    | succ J =>
      have := lvX_one hom1 (lev k + 9*(J+1))
      refine (hΦp k J).trans ((ofReal_site_level _ (Real.exp_pos _).le J
        (fun j e => Cr * Real.exp (-(cr * ((2:ℝ)^e * lvWide (K * 2^(lev k)) j)^(1-om))))
        (fun j e => (mul_pos hCr (Real.exp_pos _)).le)).le.trans
        (ENNReal.ofReal_le_ofReal ((hlev (i + z k) (lev k) J).trans
          (cmp C₃ c₃ _ (le_max_left _ _) (min_le_left _ _) (by linarith)))))
  have fin : ∀ᵐ w ∂μ, ∀ k, ∃ J₀, ∀ J, J₀ ≤ J → clocksOf N M w ∉ Φ k J := by
    rw [ae_all_iff]
    intro k
    have sm : Summable fun J : ℕ =>
        max C₃ K * Real.exp (-(min c₃ c * lvX om (lev k + 9*J))) :=
      (lvX_summable hom1 hc₄ (lev k)).mul_left _
    have hs : ∑' J, μ {w | clocksOf N M w ∈ Φ k J} ≠ ∞ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top ((tsum_le_tsum (pJ k)).trans_eq
        (ENNReal.ofReal_tsum_of_nonneg (fun J => (mul_pos hC₄ (Real.exp_pos _)).le) sm).symm)
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 (measure_limsup_atTop_eq_zero hs)] with w hw
    rw [mem_limsup_iff_frequently_mem, not_frequently, eventually_atTop] at hw
    exact hw
  have hn := (depth_and_good hm.1).2
  have same : ∀ᵐ w ∂μ, seen t age h (countsOf (clocksOf N M w)) = U h w := by
    filter_upwards [hn] with w hw
    change seen t age h (countsOf (fieldOf (N w) full)) = sites (N w) t age h
    rw [countsOf_field hw.1,seen_eq hp hs hw]
  have allow : ∀ k J, h + lvLoss (K * 2^(lev k)) J ≤ D * 2^(lev k + 9*J) := by
    intro k J
    have h₁ := lvLoss_le (hρ k) J
    rw [lvRad_pow] at h₁
    have h₂ : (2:ℝ)^(lev k) ≤ 2^(lev k + 9*J) := pow_le_pow_right₀ one_le_two (Nat.le_add_right _ _)
    have h₃ : h ≤ (2:ℝ)^(lev k + 9*J) / c₀ := by
      rw [le_div_iff₀ hc₀]; linarith [(hk k).1, mul_comm c₀ h]
    calc _ ≤ (2:ℝ)^(lev k + 9*J) / c₀ + 2540 * (K * 2^(lev k + 9*J)) := add_le_add h₃ h₁
      _ = _ := by rw [hDdef]; ring
  -- the slots of a level
  have hslot : ∀ l : ℕ, ∃ g : Fin (Cell.FixedCount.budget A ((2:ℝ)^l)) → Option ℕ,
      (∀ q k, g q = some k → k ∈ {k | lev k ≤ l}) ∧ ∀ k ∈ {k | lev k ≤ l}, ∃ q, g q = some k := by
    intro l
    refine slots_exist ?_
    have e : {k | lev k ≤ l} = {k | lev k ≤ l ∧ (fun _ _ => 0 : ClockField) ∈ (univ : Set ClockField)} := by
      ext k; simp only [mem_ofPred_eq, mem_univ, and_true]
    rw [e]
    exact (encard_levels (G := fun _ => univ) (hcount _) l).trans
      (Nat.cast_le.2 (slots_budget hK (by linarith) (by linarith) l))
  choose g hg₁ hg₂ using hslot
  let T : ℕ → ℕ → Set ClockField := fun k J => {x | i ∈ seen t age h (countsOf x)} ∩ F k ∩
    (Φ k J ∩ {x | ∀ J', J < J' → x ∉ Φ k J'})
  have hT : ∀ k J, MeasurableSet (T k J) := by
    intro k J
    have e : {x : ClockField | ∀ J', J < J' → x ∉ Φ k J'} = ⋂ J', ⋂ _ : J < J', (Φ k J')ᶜ := by
      ext x; simp only [mem_ofPred_eq, mem_iInter, mem_compl_iff]
    refine ((countsOf_meas (seen_mem t age h i)).inter (IsLocal.measurableSet (hk k).2.2.1)).inter
      ((hΦm k J).inter ?_)
    rw [e]
    exact MeasurableSet.iInter fun J' => MeasurableSet.iInter fun _ => (hΦm k J').compl
  let S : (l : ℕ) → Fin (Cell.FixedCount.budget A ((2:ℝ)^l)) → Set Ω := fun l q =>
    ⋃ k, ⋃ J, {_w | g l q = some k ∧ lev k + 9*J = l} ∩ {w | clocksOf N M w ∈ T k J}
  refine ⟨S,fun l q => ?_,?_,?_⟩
  · exact (MeasurableSet.iUnion fun k => MeasurableSet.iUnion fun J =>
      (MeasurableSet.const _).inter (clocks_meas hm (hT k J))).nullMeasurableSet
  · filter_upwards [fin, same] with w hw e
    constructor
    · rintro ⟨hi,k,-,hF⟩
      obtain ⟨J₀,hJ₀⟩ := hw k
      have h0 : clocksOf N M w ∈ Φ k 0 := by rw [hΦ0]; exact hF
      obtain ⟨J,hJ,hJ'⟩ := largest_level h0 hJ₀
      obtain ⟨q,hq⟩ := hg₂ (lev k + 9*J) k (Nat.le_add_right _ _)
      have loss : 0 ≤ lvLoss (K * 2^(lev k)) J := by unfold lvLoss; positivity
      refine ⟨lev k + 9*J,by linarith [allow k J],q,mem_iUnion.2 ⟨k,mem_iUnion.2 ⟨J,⟨hq,rfl⟩,
        ⟨?_,hF⟩,hJ,hJ'⟩⟩⟩
      change i ∈ seen t age h (countsOf (clocksOf N M w))
      rw [e]; exact hi
    · rintro ⟨l,-,q,hw⟩
      obtain ⟨k,hw⟩ := mem_iUnion.1 hw
      obtain ⟨J,-,⟨hi,hF⟩,-⟩ := mem_iUnion.1 hw
      refine ⟨?_,k,mem_univ _,hF⟩
      exact (show i ∈ U h w from e ▸ (show i ∈ seen t age h (countsOf (clocksOf N M w)) from hi))
  · intro j l _ q
    rcases em (∃ k J, g l q = some k ∧ lev k + 9*J = l) with ⟨k,J,hq,rfl⟩ | no
    · have sub : S (lev k + 9*J) q ⊆ {w | clocksOf N M w ∈ T k J} := by
        intro w hw
        obtain ⟨k',hw⟩ := mem_iUnion.1 hw
        obtain ⟨J',⟨hq',e⟩,hw⟩ := mem_iUnion.1 hw
        obtain rfl : k = k' := Option.some.inj (hq.symm.trans hq')
        obtain rfl : J = J' := by omega
        exact hw
      have loss : 0 ≤ lvLoss (K * 2^(lev k)) J := by unfold lvLoss; positivity
      obtain ⟨b₁,b₂⟩ := near_budget (A := A) hK hD hQ hh (by linarith) (by linarith) (i + z k)
        (J := J) (by linarith [allow k J]) (hm₂ k)
      have s₁ : Cell.FixedCount.charge μ (S (lev k + 9*J) q) (Z h) 0 j ≤
          ∫⁻ w, (Φ k J ∩ {x | ∀ J', J < J' → x ∉ Φ k J'}).indicator
            (witnessWeight t age h 0 j i) (clocksOf N M w) ∂μ := by
        refine lintegral_mono_ae ?_
        filter_upwards [hn,same] with w hw e'
        by_cases g₀ : w ∈ S (lev k + 9*J) q
        · obtain ⟨⟨hi,-⟩,hΦ⟩ := sub g₀
          have hi' : i ∈ sites (N w) t age h := by
            change i ∈ seen t age h (countsOf (clocksOf N M w)) at hi
            rwa [e'] at hi
          rw [indicator_of_mem g₀,indicator_of_mem hΦ]
          change ((count (N w) t age h:ℝ≥0∞) + (↑(0:ℕ):ℝ≥0∞))^j ≤
            witnessWeight t age h 0 j i (fieldOf (N w) full)
          rw [weight_eq hp hs hw,indicator_of_mem
            (show _ ∈ {n | ∃ k ∈ sites n t age h, |i-k| ≤ ((0:ℕ):ℤ)} from ⟨i,hi',by simp⟩)]
        · rw [indicator_of_notMem g₀]
          exact zero_le
      have s₂ : (∫⁻ w, witnessWeight t age (h + lvLoss (K * 2^(lev k)) J)
          (m (lev k + 9*J)) j i (clocksOf N M w) ∂μ) ≤
          byWitness μ N t age j (D * 2^(lev k + 9*J)) (m (lev k + 9*J)) i := by
        rw [← weight_integral hp hs hn]
        refine lintegral_mono_ae ?_
        filter_upwards [hn] with w hw
        exact weight_mono hp hs hw (allow k J)
      have num : (2:ℝ≥0∞) * ENNReal.ofReal
            (max C₃ K * Real.exp (-(min c₃ c * lvX om (lev k + 9*J)))) ≤
          ENNReal.ofReal (A * Real.exp (-(min c₃ c * ((2:ℝ)^(lev k + 9*J))^(1-om)))) := by
        rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num), ← lvX_eq,
          ← mul_assoc]
        exact ENNReal.ofReal_le_ofReal
          (mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le)
      refine s₁.trans ((hmain k J j _ b₁ b₂).trans ?_)
      rw [← mul_assoc]
      exact mul_le_mul' ((mul_le_mul' le_rfl (pJ k J)).trans num) s₂
    · have e : S l q = ∅ := by
        refine eq_empty_of_forall_notMem fun w hw => ?_
        obtain ⟨k,hw⟩ := mem_iUnion.1 hw
        obtain ⟨J,hq,-⟩ := mem_iUnion.1 hw
        exact no ⟨k,J,hq⟩
      rw [e, Cell.FixedCount.charge]
      simp only [indicator_empty, lintegral_zero, zero_le]

end TetrominoDeposition.Sh.AnchorMoment
