/-
Le Chen. L:rc-four: the cover events of 4A together with returns at four sites, on the
duplicated ring. Book, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.FourSites.Target
public import TetrominoDeposition.Ring.FourSites.Readers
public import TetrominoDeposition.Ring.FourSites.Packing
public import TetrominoDeposition.Ring.FourCover.Closure
public import TetrominoDeposition.Ring.ConditionalLocal.Closure
public import TetrominoDeposition.Cell.FiniteAssociation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set

namespace TetrominoDeposition.Ring

open Graphical Confined Lift FourCover

namespace FourSites

/-- A centre whose interval meets the window of a site modulo L lies
within (D₀ + 1) W of that site modulo L. -/
lemma near_offset {L : ℕ} [NeZero L] {z x y y' r : ℤ} {W D₀ : ℝ}
    (hy : y ∈ Icc (z - r) (z + r)) (hy' : |(y' : ℝ) - x| ≤ W) (hr : (r : ℝ) ≤ D₀ * W)
    (he : rep L y = rep L y') :
    ∃ k : ℤ, |((z - x - k*L : ℤ) : ℝ)| ≤ (D₀ + 1) * W := by
  have hv : ZMod.val (y : ZMod L) = ZMod.val (y' : ZMod L) := by
    simp only [rep] at he
    exact_mod_cast he
  have hz : (y : ZMod L) = (y' : ZMod L) := ZMod.val_injective L hv
  obtain ⟨k, hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub y y' L).mp hz
  refine ⟨-k, ?_⟩
  have e : ((z - x - -k*L : ℤ) : ℝ) = ((z - y : ℤ) : ℝ) + ((y' : ℝ) - x) := by
    have h' : ((y' - y : ℤ) : ℝ) = ((L * k : ℤ) : ℝ) := by rw [hk]
    push_cast at h' ⊢
    linarith
  rw [e]
  have h1 : |((z - y : ℤ) : ℝ)| ≤ r := by
    have : |z - y| ≤ r := abs_le.mpr ⟨by linarith [hy.2], by linarith [hy.1]⟩
    exact_mod_cast this
  calc _ ≤ |((z - y : ℤ) : ℝ)| + |(y' : ℝ) - x| := abs_add_le _ _
    _ ≤ (D₀ + 1) * W := by linarith

/-- The choice of C₀ beats the product of the probabilities. -/
lemma exp_le {q C₁ C₀ y : ℝ} {N₀ c : ℕ} (hq0 : 0 < q) (hq1 : q ≤ 1)
    (hC : (C₁ + N₀) * (-Real.log q) + 1 ≤ C₀) (hy : 1 ≤ y) (hc : (c : ℝ) ≤ C₁ * y) :
    Real.exp (-(C₀ * y)) ≤ q ^ c * q ^ N₀ / 2 := by
  have hlq : Real.log q ≤ 0 := Real.log_nonpos hq0.le hq1
  have e : q ^ c * q ^ N₀ = Real.exp (((c + N₀ : ℕ) : ℝ) * Real.log q) := by
    rw [← pow_add, ← Real.log_pow, Real.exp_log (pow_pos hq0 _)]
  rw [e]
  have h2 : (2:ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1:ℝ)]
  have h1 : C₁ * y * Real.log q ≤ (c:ℝ) * Real.log q := mul_le_mul_of_nonpos_right hc hlq
  have hN0 : (0:ℝ) ≤ N₀ := Nat.cast_nonneg N₀
  have hN : (N₀:ℝ) ≤ N₀ * y := by nlinarith
  have h3 : N₀ * y * Real.log q ≤ (N₀:ℝ) * Real.log q := mul_le_mul_of_nonpos_right hN hlq
  have h4 : ((C₁ + N₀) * (-Real.log q) + 1) * y ≤ C₀ * y :=
    mul_le_mul_of_nonneg_right hC (by linarith)
  have key : -(C₀ * y) + 1 ≤ ((c + N₀ : ℕ) : ℝ) * Real.log q := by
    push_cast
    linarith
  have h5 := Real.exp_le_exp.mpr key
  rw [Real.exp_add] at h5
  have hpos := Real.exp_pos (-(C₀ * y))
  nlinarith [mul_le_mul_of_nonneg_left h2 hpos.le]

end FourSites

open FourSites

/-- Take the centres and events of 4A, and the return events of
ConditionalLocal at the four sites, with failure probability ε each.
Centres whose interval meets a site window modulo L are few: they are
W/4 apart modulo L. The other centres read clocks disjoint from the
return events, so their joint event is independent of the returns. The
near centres are associated with the far ones. Hence the probability is
at least ½ q₀^(N₀ + #centres), with 4ε ≤ ½ q₀^N₀. -/
theorem fourSitesBound.{u} : FourSitesBound.{u} := by
  classical
  intro α ha
  obtain ⟨exist, cover⟩ := fourCoverBound.{u} α ha
  refine ⟨exist, ?_⟩
  intro B t₀ a R A c hr hA hc δ t₁ p hδ hp Cj pj hCj hpj
  obtain ⟨M, D₀, q₀, C₁, S₁, hM, hD₀, hq₀, hC₁, hS₁t₀, hS₁t₁, hcov⟩ :=
    cover B t₀ a R A c hr hA hc δ t₁ p hδ hp
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = min q₀ 1 := ⟨_, rfl⟩
  have hq0 : 0 < q := hq ▸ lt_min hq₀ one_pos
  have hq1 : q ≤ 1 := hq ▸ min_le_right _ _
  have hqq : q ≤ q₀ := hq ▸ min_le_left _ _
  obtain ⟨n₁, hn₁⟩ : ∃ n : ℕ, n = ⌊8 * (D₀ + 1)⌋₊ + 1 := ⟨_, rfl⟩
  obtain ⟨N₀, hN₀⟩ : ∃ n : ℕ, n = 4 * n₁ := ⟨_, rfl⟩
  have hε : 0 < q ^ N₀ / 8 := by positivity
  obtain ⟨K₀, S₂, hK₀, hS₂, hloc⟩ :=
    (conditionalLocal.{u} α ha).2 B t₀ a R A c hr hA hc Cj pj (q ^ N₀ / 8) hCj hpj hε
  obtain ⟨S₃, -, -, hSB⟩ := large_scale hr t₁
  obtain ⟨C₀, hC⟩ : ∃ C : ℝ, C = max (max C₁ 3) ((C₁ + N₀) * (-Real.log q) + 1) := ⟨_, rfl⟩
  have hC1 : C₁ ≤ C₀ := by rw [hC]; exact (le_max_left C₁ 3).trans (le_max_left _ _)
  have hC3 : 3 ≤ C₀ := by rw [hC]; exact (le_max_right C₁ 3).trans (le_max_left _ _)
  have hCbig : (C₁ + N₀) * (-Real.log q) + 1 ≤ C₀ := by rw [hC]; exact le_max_right _ _
  refine ⟨M, K₀, C₀, max S₁ (max S₂ S₃), hM, hK₀, by linarith,
    hS₁t₀.trans (le_max_left _ _), hS₁t₁.trans (le_max_left _ _), ?_⟩
  intro Ω _ P _ N Kb hm v hpen hshort hjoin X s t hst hS b L _ hL x
  have hS1 : S₁ ≤ (t:ℝ) - s := (le_max_left _ _).trans hS
  have hS2 : S₂ ≤ (t:ℝ) - s := ((le_max_left _ _).trans (le_max_right _ _)).trans hS
  have hS3 : S₃ ≤ (t:ℝ) - s := ((le_max_right _ _).trans (le_max_right _ _)).trans hS
  have hb2 : 2 ≤ b := hSB _ hS3
  have hW : 4 ≤ b^2 := by nlinarith
  have hWpos : 0 < b^2 := by linarith
  have hL1 : C₁ * b^2 ≤ L := (mul_le_mul_of_nonneg_right hC1 hWpos.le).trans hL
  have hL3' : 3 * b^2 ≤ L := (mul_le_mul_of_nonneg_right hC3 hWpos.le).trans hL
  have hL3 : 3 ≤ L := by
    have : (3:ℝ) ≤ L := by nlinarith
    exact_mod_cast this
  have hy1 : 1 ≤ (L:ℝ) / b^2 := by rw [le_div_iff₀ hWpos]; linarith
  -- the cover of 4A
  obtain ⟨cs, G, -, hcard, -, hsep, hGE, hGm, hGd, hGp, hdet, -⟩ :=
    hcov Ω P N Kb hm hpen hshort s t hst hS1 L hL1
  obtain ⟨Ic, hIc⟩ : ∃ f : ℤ → Set ℤ, f = fun z => Icc (z - ⌊D₀ * b^2⌋) (z + ⌊D₀ * b^2⌋) :=
    ⟨_, rfl⟩
  have hGE' : ∀ z ∈ cs, ∃ E : Set (Cell.Observation → ℕ), MeasurableSet E ∧
      G z = {Y | ringData L (Ic z) s t Y ∈ E} := by
    subst hIc
    exact hGE
  choose! Ez hEzm hEz using hGE'
  have hGd' : ∀ z ∈ cs, Cell.MonotoneByInsertion P α (Cell.clocksOf N Kb) false (G z) := hGd
  have hGp' : ∀ z ∈ cs, q ≤ P.real (Cell.clocksOf N Kb ⁻¹' G z) :=
    fun z hz => hqq.trans (hGp z hz)
  have hdet' : ∀ (n : Counts) (m : Cell.Bits), regular n → (∀ z ∈ cs, Cell.fieldOf n m ∈ G z) →
      fullPaths (fun T : Time => doubled (word L n m T)) s t (v * ((t : ℝ) - s) - δ * b) ∧
      allCuts (fun T : Time => doubled (word L n m T)) s t
        (fun a₁ a₂ x y q => Box.bound v (1/(4*b)) (M*b) a₁ a₂ x y q) := hdet
  have hcard' : (cs.card : ℝ) ≤ C₁ * ((L:ℝ) / b^2) := by rw [← mul_div_assoc]; exact hcard
  have hsep' : ∀ z ∈ cs, ∀ z' ∈ cs, z ≠ z' → ∀ k : ℤ,
      b^2/4 ≤ |((z - z' - k*L : ℤ) : ℝ)| := hsep
  have hrD : ((⌊D₀ * b^2⌋ : ℤ) : ℝ) ≤ D₀ * b^2 := Int.floor_le _
  -- the returns of ConditionalLocal at the four sites
  obtain ⟨J, hJ⟩ : ∃ J : Fin 4 → Set ℤ, J = fun i => {y : ℤ | |(y : ℝ) - x i| ≤ b^2} :=
    ⟨_, rfl⟩
  have hinjJ : ∀ i, InjOn (fun y : ℤ => (y : ZMod L)) (J i) := by
    intro i
    subst hJ
    change InjOn _ {y : ℤ | |(y : ℝ) - x i| ≤ b^2}
    rw [interval_ball]
    refine inj_interval L (x i) ⌊b^2⌋ ?_
    have h1 : ((⌊b^2⌋ : ℤ) : ℝ) ≤ b^2 := Int.floor_le _
    have h2 : 2 * ((⌊b^2⌋ : ℤ) : ℝ) < L := by nlinarith
    exact_mod_cast h2
  have hl : ∀ i : Fin 4, ∃ H : Set (Cell.Observation → ℕ), MeasurableSet H ∧
      (∀ (n : Counts) (m : Cell.Bits), regular n →
        ringData L (J i) s t (Cell.fieldOf n m) ∈ H →
        Returns.onWord s t (x i) {y : ℤ | |(y : ℝ) - x i| ≤ b^2} v (K₀ * b)
          (fun T : Time => doubled (word L n m T))) ∧
      P.real {ω | ringData L (J i) s t (Cell.clocksOf N Kb ω) ∈ Hᶜ} ≤ q ^ N₀ / 8 := by
    intro i
    have hinj := hinjJ i
    subst hJ
    obtain ⟨H, hHm, -, -, hε', hring⟩ := hloc Ω P N Kb hm hpen hjoin s t hst hS2 (x i)
    obtain ⟨hw, -, heq⟩ := hring L hL3 hinj
    exact ⟨H, hHm, fun n m hn h => ((hw n m hn).2).mp h, heq.trans_le hε'⟩
  choose H hHm hHret hHε using hl
  -- near and far centres
  obtain ⟨Near, hNear⟩ : ∃ f : ℤ → Prop,
      f = fun z => ∃ i : Fin 4, ∃ y ∈ Ic z, ∃ y' ∈ J i, rep L y = rep L y' := ⟨_, rfl⟩
  obtain ⟨Dz, hDz⟩ : ∃ D : ℤ → Set Cell.ClockField,
      D = fun z => if z ∈ cs then G z else univ := ⟨_, rfl⟩
  have hDzcs : ∀ z ∈ cs, Dz z = G z := by
    intro z hz
    simp [hDz, hz]
  have hDzm : ∀ z, MeasurableSet (Dz z) := by
    intro z
    by_cases hz : z ∈ cs
    · rw [hDzcs z hz]
      exact hGm z hz
    · simp [hDz, hz]
  have hDzd : ∀ z, Cell.MonotoneByInsertion P α (Cell.clocksOf N Kb) false (Dz z) := by
    intro z
    by_cases hz : z ∈ cs
    · rw [hDzcs z hz]
      exact hGd' z hz
    · have e : Dz z = univ := by simp [hDz, hz]
      rw [e]
      intro p _
      exact Filter.Eventually.of_forall fun u => Filter.Eventually.of_forall fun ω => by simp
  set near := cs.filter Near with hnear
  set far := cs.filter (fun z => ¬ Near z) with hfar
  obtain ⟨hA₁m, hA₁d, hA₁p⟩ := Cell.family_bound hm Dz hDzm hDzd near
  obtain ⟨hA₂m, hA₂d, hA₂p⟩ := Cell.family_bound hm Dz hDzm hDzd far
  have hmem : ∀ Y, Y ∈ (⋂ z ∈ near, Dz z) ∩ (⋂ z ∈ far, Dz z) ↔ ∀ z ∈ cs, Y ∈ G z := by
    intro Y
    simp only [mem_inter_iff, mem_iInter, near, far, Finset.mem_filter]
    constructor
    · rintro ⟨h1, h2⟩ z hz
      rw [← hDzcs z hz]
      by_cases hN : Near z
      · exact h1 z ⟨hz, hN⟩
      · exact h2 z ⟨hz, hN⟩
    · intro h
      refine ⟨fun z hz => ?_, fun z hz => ?_⟩
      · rw [hDzcs z hz.1]
        exact h z hz.1
      · rw [hDzcs z hz.1]
        exact h z hz.1
  -- few near centres
  have hcardN : near.card ≤ N₀ := by
    let f : Fin 4 → Finset ℤ := fun i =>
      cs.filter (fun z => ∃ k : ℤ, |((z - x i - k*L : ℤ) : ℝ)| ≤ (D₀ + 1) * b^2)
    have hsub : near ⊆ Finset.univ.biUnion f := by
      intro z hz
      obtain ⟨hzc, hN⟩ := Finset.mem_filter.mp hz
      rw [hNear] at hN
      obtain ⟨i, y, hy, y', hy', he⟩ := hN
      have hy2 : y ∈ Icc (z - ⌊D₀ * b^2⌋) (z + ⌊D₀ * b^2⌋) := by rw [hIc] at hy; exact hy
      have hy'2 : |(y' : ℝ) - x i| ≤ b^2 := by rw [hJ] at hy'; exact hy'
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, f, Finset.mem_filter]
      exact ⟨i, hzc, near_offset hy2 hy'2 hrD he⟩
    have hf : ∀ i, (f i).card ≤ n₁ := fun i => hn₁ ▸
      packing hWpos (x i) hsep' (Finset.filter_subset _ _) (fun z hz => (Finset.mem_filter.mp hz).2)
    calc near.card ≤ (Finset.univ.biUnion f).card := Finset.card_le_card hsub
      _ ≤ ∑ i, (f i).card := Finset.card_biUnion_le
      _ ≤ ∑ _i : Fin 4, n₁ := Finset.sum_le_sum fun i _ => hf i
      _ = N₀ := by simp [hN₀]
  have pA₁ : q ^ N₀ ≤ P.real (Cell.clocksOf N Kb ⁻¹' ⋂ z ∈ near, Dz z) := by
    refine le_trans ?_ hA₁p
    refine (pow_le_pow_of_le_one hq0.le hq1 hcardN).trans ?_
    rw [← Finset.prod_const]
    refine Finset.prod_le_prod₀ (fun _ _ => hq0.le) fun z hz => ?_
    have hzc := (Finset.mem_filter.mp hz).1
    rw [hDzcs z hzc]
    exact hGp' z hzc
  have pA₂ : q ^ cs.card ≤ P.real (Cell.clocksOf N Kb ⁻¹' ⋂ z ∈ far, Dz z) := by
    refine le_trans ?_ hA₂p
    refine (pow_le_pow_of_le_one hq0.le hq1 (Finset.card_filter_le cs (fun z => ¬ Near z))).trans ?_
    rw [← Finset.prod_const]
    refine Finset.prod_le_prod₀ (fun _ _ => hq0.le) fun z hz => ?_
    have hzc := (Finset.mem_filter.mp hz).1
    rw [hDzcs z hzc]
    exact hGp' z hzc
  have assoc := Cell.same_direction hm hA₁m hA₂m hA₁d hA₂d
  -- the far centres and the returns read disjoint clocks
  set F : Set Cell.ClockField := {Y | ∀ i, ringData L (J i) s t Y ∈ H i} with hF
  set T₁ : Set ℤ := {u | ∃ i, ∃ y ∈ J i, rep L y = u} with hT₁
  set T₂ : Set ℤ := {u | ∃ z ∈ far, ∃ y ∈ Ic z, rep L y = u} with hT₂
  have hdisj : Disjoint T₂ T₁ := by
    refine Set.disjoint_left.mpr ?_
    rintro u ⟨z, hz, y, hy, hu⟩ ⟨i, y', hy', hu'⟩
    apply (Finset.mem_filter.mp hz).2
    rw [hNear]
    exact ⟨i, y, hy, y', hy', hu.trans hu'.symm⟩
  have hind := tags_indep hm hdisj s t
  have hE₂m : MeasurableSet (⋂ z ∈ far, pull L (Ic z) ⁻¹' Ez z) :=
    Finset.measurableSet_biInter far fun z hz =>
      pull_meas L (Ic z) (hEzm z (Finset.mem_filter.mp hz).1)
  have hE₁m : MeasurableSet (⋂ i, pull L (J i) ⁻¹' H i) :=
    MeasurableSet.iInter fun i => pull_meas L (J i) (hHm i)
  have hpre₂ : Cell.clocksOf N Kb ⁻¹' (⋂ z ∈ far, Dz z) =
      (fun ω => Cell.region (tagRegion T₂ s t) (Cell.fieldOf (N ω) (Kb ω))) ⁻¹'
        (⋂ z ∈ far, pull L (Ic z) ⁻¹' Ez z) := by
    ext ω
    simp only [mem_preimage, mem_iInter]
    refine forall₂_congr fun z hz => ?_
    have hzc := (Finset.mem_filter.mp hz).1
    rw [hDzcs z hzc, hEz z hzc, mem_ofPred_eq,
      ringData_pull (T := T₂) (fun y hy => ⟨z, hz, y, hy, rfl⟩)]
    rfl
  have hpre₁ : Cell.clocksOf N Kb ⁻¹' Fᶜ =
      (fun ω => Cell.region (tagRegion T₁ s t) (Cell.fieldOf (N ω) (Kb ω))) ⁻¹'
        (⋂ i, pull L (J i) ⁻¹' H i)ᶜ := by
    ext ω
    simp only [F, mem_preimage, mem_compl_iff, mem_ofPred_eq, mem_iInter]
    refine not_congr (forall_congr' fun i => ?_)
    rw [ringData_pull (T := T₁) (fun y hy => ⟨i, y, hy, rfl⟩)]
    rfl
  have hmul : P.real (Cell.clocksOf N Kb ⁻¹' (⋂ z ∈ far, Dz z) ∩ Cell.clocksOf N Kb ⁻¹' Fᶜ) =
      P.real (Cell.clocksOf N Kb ⁻¹' (⋂ z ∈ far, Dz z)) * P.real (Cell.clocksOf N Kb ⁻¹' Fᶜ) := by
    have h := hind.measure_inter_preimage_eq_mul _ _ hE₂m hE₁m.compl
    rw [← hpre₂, ← hpre₁] at h
    simp only [measureReal_def, h, ENNReal.toReal_mul]
  have pF : P.real (Cell.clocksOf N Kb ⁻¹' Fᶜ) ≤ q ^ N₀ / 2 := by
    have hsub : Cell.clocksOf N Kb ⁻¹' Fᶜ ⊆
        ⋃ i, {ω | ringData L (J i) s t (Cell.clocksOf N Kb ω) ∈ (H i)ᶜ} := by
      intro ω hω
      simp only [F, mem_preimage, mem_compl_iff, mem_ofPred_eq, not_forall] at hω
      obtain ⟨i, hi⟩ := hω
      exact mem_iUnion.mpr ⟨i, hi⟩
    calc _ ≤ P.real (⋃ i, {ω | ringData L (J i) s t (Cell.clocksOf N Kb ω) ∈ (H i)ᶜ}) :=
          measureReal_mono hsub
      _ ≤ ∑ i, P.real {ω | ringData L (J i) s t (Cell.clocksOf N Kb ω) ∈ (H i)ᶜ} :=
          measureReal_iUnion_fintype_le _
      _ ≤ ∑ _i : Fin 4, q ^ N₀ / 8 := Finset.sum_le_sum fun i _ => hHε i
      _ = q ^ N₀ / 2 := by simp; ring
  have hsplit : P.real (Cell.clocksOf N Kb ⁻¹' ((⋂ z ∈ near, Dz z) ∩ (⋂ z ∈ far, Dz z))) ≤
      P.real (Cell.clocksOf N Kb ⁻¹' (((⋂ z ∈ near, Dz z) ∩ (⋂ z ∈ far, Dz z)) ∩ F)) +
      P.real (Cell.clocksOf N Kb ⁻¹' (⋂ z ∈ far, Dz z) ∩ Cell.clocksOf N Kb ⁻¹' Fᶜ) := by
    refine (measureReal_mono ?_).trans (measureReal_union_le _ _)
    intro ω hω
    by_cases hFω : Cell.clocksOf N Kb ω ∈ F
    · exact Or.inl ⟨hω, hFω⟩
    · exact Or.inr ⟨hω.2, hFω⟩
  have hlow : q ^ cs.card * q ^ N₀ / 2 ≤
      P.real (Cell.clocksOf N Kb ⁻¹' (((⋂ z ∈ near, Dz z) ∩ (⋂ z ∈ far, Dz z)) ∩ F)) := by
    have h0 : 0 ≤ P.real (Cell.clocksOf N Kb ⁻¹' (⋂ z ∈ far, Dz z)) := measureReal_nonneg
    have hqN : 0 ≤ q ^ N₀ := pow_nonneg hq0.le _
    nlinarith [mul_le_mul_of_nonneg_right pA₁ h0, mul_le_mul_of_nonneg_left pF h0,
      mul_le_mul_of_nonneg_right pA₂ hqN]
  -- the event as a reader of all lifts
  have hEm : MeasurableSet ((⋂ z ∈ cs, FourSites.restrict (Ic z) ⁻¹' Ez z) ∩
      ⋂ i, FourSites.restrict (J i) ⁻¹' H i) :=
    (Finset.measurableSet_biInter cs fun z hz => restrict_meas (Ic z) (hEzm z hz)).inter
      (MeasurableSet.iInter fun i => restrict_meas (J i) (hHm i))
  have hrep : ((⋂ z ∈ near, Dz z) ∩ (⋂ z ∈ far, Dz z)) ∩ F =
      {Y | ringData L univ s t Y ∈ (⋂ z ∈ cs, FourSites.restrict (Ic z) ⁻¹' Ez z) ∩
        ⋂ i, FourSites.restrict (J i) ⁻¹' H i} := by
    ext Y
    rw [mem_inter_iff, hmem]
    simp only [F, mem_ofPred_eq, mem_inter_iff, mem_iInter, mem_preimage, ← ringData_restrict]
    refine and_congr (forall₂_congr fun z hz => ?_) Iff.rfl
    rw [hEz z hz]
    rfl
  refine ⟨((⋂ z ∈ near, Dz z) ∩ (⋂ z ∈ far, Dz z)) ∩ F, ⟨_, hEm, hrep⟩, ?_, ?_, ?_⟩
  · rw [hrep]
    exact ringData_meas L univ s t hEm
  · rw [mul_div_assoc]
    exact (exp_le hq0 hq1 hCbig hy1 hcard').trans hlow
  · intro n m hn hG w
    obtain ⟨hAA, hFn⟩ := hG
    obtain ⟨h1, h2⟩ := hdet' n m hn ((hmem _).mp hAA)
    exact ⟨h1, h2, fun i => hHret i n m hn (hFn i)⟩

end TetrominoDeposition.Ring
