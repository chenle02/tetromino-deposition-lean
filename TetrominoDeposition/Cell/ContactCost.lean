/-
Le Chen. The cost of a good contact at a fixed time and a fixed cut. Book, Chapter 15. The
clocks of one slab are drawn again. The new field has the ordinary law and the old prefix, and
with probability at least exp(−1.2 ℓ I(b)) the time s is one of its last contacts.
After resampling some clocks, we look for a contact from the original sample near the last
contact in the new sample. This idea comes from Two sources and the fluctuation scale in planar
first-passage percolation, a manuscript of the FPP-fluctuations project, and from
Section 5 of the Hexagon preprint Fluctuations and curvature in planar first-passage percolation
contributed by Scott Armstrong.
-/
module

public import TetrominoDeposition.Cell.ContactChange
public import TetrominoDeposition.Cell.ContactMarks
public import TetrominoDeposition.Cell.SlabRedrawReal
public import TetrominoDeposition.Cell.SlabChain
public import TetrominoDeposition.Cell.LateReplacementClosure
public import TetrominoDeposition.Cell.PowerReturnSpeed

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace TetrominoDeposition.Cell.ContactCost

open Graphical IncrementSupply Competition Redraw SpatialTest BoxRedraw Slab ContactMarks

universe u

variable {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {α : unitInterval} {N : Ω → Counts} {M : Ω → Bits}

/-- If each field of G reaches one of finitely many events after its redraw with
probability at least ε, then ε P(G) is at most the sum of their probabilities. -/
lemma draw_cost (hm : MarkedClocks α μ N M) {ι : Type*} (Q : Finset ι) (S : ι → Set ℤ)
    (a e : ι → Time) (hae : ∀ q, a q ≤ e q) (T : ι → Set ClockField)
    (hT : ∀ q, MeasurableSet (T q)) (ε : ℝ≥0∞) (G : Set Ω)
    (hG : ∀ᵐ ω ∂μ, ω ∈ G → ∃ q ∈ Q, ε ≤
      μ {ω' | redraw (S q) (a q) (e q) (clocksOf N M ω) (clocksOf N M ω') ∈ T q}) :
    ε * μ G ≤ ∑ q ∈ Q, μ {ω | clocksOf N M ω ∈ T q} := by
  have m := clocks_meas hm
  let X : ι → Ω × Ω → ClockField := fun q p =>
    redraw (S q) (a q) (e q) (clocksOf N M p.1) (clocksOf N M p.2)
  have hX : ∀ q, Measurable (X q) := fun q =>
    (redraw_meas _ _ _).comp ((m.comp measurable_fst).prodMk (m.comp measurable_snd))
  let f : Ω → ℝ≥0∞ := fun ω => ∑ q ∈ Q, μ (Prod.mk ω ⁻¹' (X q ⁻¹' T q))
  have hf : ∀ q, Measurable fun ω => μ (Prod.mk ω ⁻¹' (X q ⁻¹' T q)) := fun q =>
    measurable_measure_prodMk_left (hX q (hT q))
  calc ε * μ G ≤ ε * μ {ω | ε ≤ f ω} := by
        gcongr ε * ?_
        refine measure_mono_ae ?_
        filter_upwards [hG] with ω h hω
        obtain ⟨q,hq,k⟩ := h hω
        exact k.trans (Finset.single_le_sum (f := fun q => μ (Prod.mk ω ⁻¹' (X q ⁻¹' T q)))
          (fun _ _ => bot_le) hq)
    _ ≤ ∫⁻ ω, f ω ∂μ := mul_meas_ge_le_lintegral (Finset.measurable_sum _ fun q _ => hf q) ε
    _ = ∑ q ∈ Q, μ {ω | clocksOf N M ω ∈ T q} := by
        rw [lintegral_finsetSum _ fun q _ => hf q]
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [← Measure.prod_apply (hX q (hT q)), ← Measure.map_apply (hX q) (hT q)]
        change (μ.prod μ).map (fun w => redraw _ _ _ (clocksOf N M w.1) (clocksOf N M w.2)) _ = _
        rw [redraw_law hm (S q) (hae q), Measure.map_apply m (hT q)]
        rfl

/-- The fields with cut i whose last contacts, at some allowance m ≤ m₀, contain
the time s. -/
def lateAt (t s : Time) (y a i : ℤ) (m₀ : ℕ) (R : ℝ) : Set ClockField :=
  prefixAt s ⁻¹' cutGate t s y a i ∩
    ⋃ m ∈ Finset.range (m₀+1), {x | (x,(s:ℝ)) ∈ lastTimes t y a m R}

lemma lateAt_meas (t s : Time) (y a i : ℤ) (m₀ : ℕ) (R : ℝ) :
    MeasurableSet (lateAt t s y a i m₀ R) :=
  (restart_meas (fun _ => s) (cutGate_meas t s y a i)).inter
    (Finset.measurableSet_biUnion _ fun m _ =>
      measurable_prodMk_right (lastTimes_meas t y a m R))

/-- The cost at the time s and the cut i. The set Fail holds the fields on which
the regular region or the choice of the slab fails. -/
theorem site_cost (hm : MarkedClocks α μ N M) (hα : 0 < (α:ℝ)) {I : ℝ → ℝ} {C₃ C₅ L h b : ℝ}
    {w ℓ k : ℕ} (hC₅ : 1 ≤ C₅) (hL : 10^4*(9*C₅+3) ≤ L) (hh : 1 ≤ h) (hb : 0 < b)
    (hb1 : b ≤ 1/2) (hℓ : 1 ≤ ℓ) (hw : (w:ℝ) + 1 ≤ h) (hLb : L * h ≤ b * ℓ)
    (hLb' : b * ℓ ≤ 2 * L * h) {s t : Time}
    (hRs : ((k * ℓ : ℕ) : Time) + (3 * h + 5).toNNReal ≤ s) (hst : s < t) {y : ℤ} (hy : 1 ≤ y)
    (a i : ℤ) {W : ℕ → ℤ → Set ClockField} {Fail : Set ClockField}
    (hW : ∀ j < k, ∀ x, Wins (W j x) (velocity μ N (marks ∘ M) 0)
      (level (s - h.toNNReal) ℓ (j+1)) ℓ x w b)
    (hae : ∀ᵐ ω ∂μ, fieldOf (N ω) (M ω) ∉ Fail →
      Smooth (N ω) (M ω) s (((k * ℓ : ℕ) : Time) + (3 * h + 5).toNNReal) i
        (6*C₅ * (((k * ℓ : ℕ) : Time) + (3 * h + 5).toNNReal : Time)) h C₅ ∧
      ∀ x q : ℕ → ℤ, Chain (N ω) (M ω) (s - h.toNNReal) ℓ k h i x q →
        (∀ j ≤ k, |(x j : ℝ) - i| ≤ C₅ * (k * ℓ + h)) ∧
        ∃ j < k, Suitable μ N M I (W j (x j)) (velocity μ N (marks ∘ M) 0)
            (level (s - h.toNNReal) ℓ (j+1)) ℓ (x j) w b C₃ ω ∧
          |(x (j+1) : ℝ) - x j| ≤ b / 10^5 * ℓ ∧
          (q j : ℝ) ≤ (velocity μ N (marks ∘ M) 0 + b / 10^5) * ℓ) :
    ENNReal.ofReal (Real.exp (-(1.2 * ℓ * I b))) *
      μ {ω | Contact (N ω) (marks (M ω)) t s y a h ∧ cut (N ω) (marks (M ω)) t s y a = i ∧
        fieldOf (N ω) (M ω) ∉ ContactWait.silentAt s h.toNNReal i ∧
        fieldOf (N ω) (M ω) ∉ Fail} ≤
      ((k * (2*⌊C₅ * (k * ℓ + h)⌋₊ + 1) : ℕ) : ℝ≥0∞) *
        μ {ω | clocksOf N M ω ∈ lateAt t s y a i ⌊4 * b * ℓ⌋₊
          (((k * ℓ : ℕ) : Time) + (3 * h + 5).toNNReal : Time)} := by
  set R : Time := ((k * ℓ : ℕ) : Time) + (3 * h + 5).toNNReal with hRdef
  set v := velocity μ N (marks ∘ M) 0 with hvdef
  set s₁ : Time := s - h.toNNReal with hs₁def
  let m := ⌊C₅ * (k * ℓ + h)⌋₊
  let Q : Finset (ℕ × ℤ) := Finset.range k ×ˢ Finset.Icc (i-m) (i+m)
  have hQ : Q.card = k * (2*m+1) := by
    rw [Finset.card_product, Finset.card_range, Int.card_Icc]
    congr 1
    omega
  have hRr : (R:ℝ) = k*ℓ + (3*h+5) := by
    rw [hRdef, NNReal.coe_add, NNReal.coe_natCast, Nat.cast_mul,
      Real.coe_toNNReal _ (show 0 ≤ 3*h+5 by linarith)]
  have hh' : (h.toNNReal:ℝ) = h := Real.coe_toNNReal _ (by linarith)
  have hs₁ : (s:ℝ) ≤ s₁ + h := by
    have : s ≤ s₁ + h.toNNReal := le_tsub_add
    have : (s:ℝ) ≤ s₁ + h.toNNReal := by exact_mod_cast this
    linarith
  have hv := Return.speed_nonneg hm hα
  have h0 : 0 < s := lt_of_lt_of_le (by rw [← NNReal.coe_lt_coe, hRr]; push_cast; positivity) hRs
  have key := draw_cost hm Q (fun q => {z | |z - q.2| ≤ (w:ℤ)}) (fun q => level s₁ ℓ (q.1+1))
    (fun q => level s₁ ℓ (q.1+1) + ℓ) (fun _ => le_self_add)
    (fun _ => lateAt t s y a i ⌊4 * b * ℓ⌋₊ R) (fun _ => lateAt_meas t s y a i _ _)
    (ENNReal.ofReal (Real.exp (-(1.2 * ℓ * I b))))
    {ω | Contact (N ω) (marks (M ω)) t s y a h ∧ cut (N ω) (marks (M ω)) t s y a = i ∧
        fieldOf (N ω) (M ω) ∉ ContactWait.silentAt s h.toNNReal i ∧
        fieldOf (N ω) (M ω) ∉ Fail} ?_
  · rwa [Finset.sum_const, hQ, nsmul_eq_mul] at key
  have hreal : ∀ᵐ ω ∂μ, ∀ (j : ℕ) (x : ℤ), ∀ᵐ v ∂μ, ∃ (n' : Counts) (b' : Bits),
      good n' ∧ Quiet n' (level s₁ ℓ (j+1)) ∧
      redraw {z | |z - x| ≤ (w:ℤ)} (level s₁ ℓ (j+1)) (level s₁ ℓ (j+1) + ℓ) (clocksOf N M ω)
        (clocksOf N M v) = fieldOf n' b' :=
    ae_all_iff.2 fun j => ae_all_iff.2 fun x =>
      Measure.ae_ae_of_ae_prod (redraw_real hm _ le_self_add (level s₁ ℓ (j+1)))
  have hquiet : ∀ᵐ ω ∂μ, ∀ (j : ℕ) (x : ℤ), ¬ ring (N ω) x (level s₁ ℓ (j+1)) :=
    ae_all_iff.2 fun j => ae_all_iff.2 fun x => quiet_at hm.1 x _
  filter_upwards [hae,search_event hm.1,hreal,hquiet] with ω h₁ h₂ h₃ h₄ hω
  obtain ⟨hc,hi,hx,hF⟩ := hω
  obtain ⟨hS,hch⟩ := h₁ hF
  obtain ⟨x,q,hxq⟩ := chain_exists h₂.1 (M ω) s₁ ℓ k (show 0 ≤ h by linarith) i
  obtain ⟨hsite,j,hj,hsuit,hxx,hq⟩ := hch x q hxq
  refine ⟨(j,x j),Finset.mem_product.2 ⟨Finset.mem_range.2 hj,?_⟩,hsuit.2.trans ?_⟩
  · have g₃ : (x j - i).natAbs ≤ m := by
      refine Nat.le_floor ?_
      rw [Nat.cast_natAbs, Int.cast_abs, Int.cast_sub]
      exact hsite j hj.le
    exact Finset.mem_Icc.2 (by dsimp only; omega)
  refine measure_mono_ae ?_
  filter_upwards [h₃ j (x j)] with ω' hreal' hW'
  obtain ⟨n',b',hn',hq',hf⟩ := hreal'
  change redraw _ _ _ (clocksOf N M ω) (clocksOf N M ω') ∈ W j (x j) at hW'
  subst hi
  obtain ⟨m',hm',c₁,c₂⟩ := ContactChange.contact_change (C₃ := C₃) hC₅ L (6*C₅) hL le_rfl (N ω) n'
    (M ω) b' h₂.1 hn' h b v w ℓ k j hh hb hb1 hv hℓ hj hw hLb hLb' s s₁ t hRs le_rfl
    (by linarith) hst.le y a hy hc hx x q (W j (x j)) hS hxq (hsite j hj.le) hsuit.1 hxx hq
    (quiet_of_ring h₂.1.1 (h₄ j)) hq' ⟨_,hf.symm⟩ (hW j hj (x j)) (by rw [← hf]; exact hW')
  have hks : ((k*ℓ : ℕ) : Time) ≤ s₁ := by
    rw [← NNReal.coe_le_coe] at hRs ⊢
    rw [hRr] at hRs
    push_cast
    linarith
  refine ⟨?_,?_⟩
  · change prefixAt s _ ∈ cutGate _ _ _ _ _
    rw [show clocksOf N M ω = fieldOf (N ω) (M ω) from rfl,
      redraw_prefix le_self_add ((level_top hks hj).trans_le ((level_le s₁ ℓ j).trans
      tsub_le_self)) (field_sites h₂.1.1 _)]
    exact (cutGate_iff h₂.1 hst.le hy (M ω) a _).2 rfl
  · rw [hf]
    refine mem_iUnion₂.2 ⟨m',Finset.mem_range.2 (Nat.lt_succ_of_le (Nat.le_floor hm')),?_⟩
    refine mem_lastTimes hn' hy b' a ⟨by exact_mod_cast h0,by exact_mod_cast hst⟩
      (by rwa [Real.toNNReal_coe]) (e := level s₁ ℓ (j+1)) ?_ c₂
    have g₁ : s₁ ≤ level s₁ ℓ (j+1) + (((j+1)*ℓ : ℕ) : Time) := le_tsub_add
    have g₁ : (s₁:ℝ) ≤ level s₁ ℓ (j+1) + (((j+1)*ℓ : ℕ) : ℝ) := by exact_mod_cast g₁
    have g₂ : (((j+1)*ℓ : ℕ) : ℝ) ≤ ((k*ℓ : ℕ) : ℝ) := by
      exact_mod_cast Nat.mul_le_mul_right ℓ hj
    rw [hRr]
    push_cast at g₁ g₂
    linarith

end TetrominoDeposition.Cell.ContactCost
