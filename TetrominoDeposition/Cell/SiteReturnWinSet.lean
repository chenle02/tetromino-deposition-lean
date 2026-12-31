/-
Le Chen. Proof of SiteReturn, the path and the winning set: a return over the upper part of
the slab followed by a connection to z over the lower part, and the fields on which such paths
exist for every end z near x and no path exceeds. Book, Chapter 15.
-/
module

public import TetrominoDeposition.Cell.SiteReturnTarget
public import TetrominoDeposition.Cell.SlabWinSet
public import TetrominoDeposition.Cell.PowerReturnJoin
public import TetrominoDeposition.Cell.PowerConnectionTarget
public import TetrominoDeposition.Ring.DyadicBox.Concatenate

@[expose] public section
noncomputable section

open Function Set Filter MeasureTheory
open scoped ENNReal Topology

namespace TetrominoDeposition.Cell

open Graphical Competition SpatialTest BoxRedraw Return Slab Ring.Confined Ring.Lift

universe u

namespace SiteReturn

variable {n n' : Counts} {M M' : Bits} {s t s₀ ℓ : Time} {x z q : ℤ} {V : Set ℤ}

lemma window_bottom (s t : Time) : Ioc s t ∩ {s} = ∅ := by
  ext v
  simp only [mem_inter_iff, mem_singleton_iff, mem_empty_iff_false, iff_false, not_and]
  rintro hv rfl
  exact lt_irrefl _ hv.1

lemma window_top (s t : Time) : Ioc s t ∩ Ioi s = Ioc s t := inter_eq_left.2 fun _ hv => hv.1

/-- A segment over (s,t] is one route. -/
lemma trace_of_segment (h : Ring.Box.segment n M s (Ioc s t) x z q V) :
    traceLine n M s (Ioc s t) x z q V := by
  obtain ⟨z',r,p,U,W,h₁,⟨cs,h₂,rfl⟩,rfl,rfl⟩ := h
  rw [window_top] at h₁
  rw [window_bottom] at h₂
  cases h₂ with
  | stop _ =>
    have e : seen z (Ring.Lift.visits z []) = {z} := by simp [seen, Ring.Lift.visits]
    rw [e, add_zero, union_singleton, insert_eq_of_mem (Ring.Box.trace_terminal h₁)]
    exact h₁
  | step hu => exact absurd hu (notMem_empty _)

lemma segment_of_trace (h : traceLine n M s (Ioc s t) x z q V) :
    Ring.Box.segment n M s (Ioc s t) x z q V := by
  refine ⟨z,q,0,V,{z},by rw [window_top]; exact h,?_,by rw [add_zero],?_⟩
  · rw [window_bottom]
    exact ⟨[],.stop fun _ hv => hv.elim,by simp [seen, Ring.Lift.visits]⟩
  · rw [union_singleton, insert_eq_of_mem (Ring.Box.trace_terminal h)]

/-- A return over the upper part and a connection at tolerance 1 over the lower part. -/
theorem reaches_join {ℓ₁ ℓ₂ : Time} {v W C w w' : ℝ} {q₁ : ℤ}
    (h₁ : Returns n M (s₀ + ℓ₂) ℓ₁ x w q₁) (h₂ : ConnectedSlab n M v s₀ ℓ₂ x W 1 C)
    (hW : 0 ≤ W) (hz : |(z:ℝ) - x| ≤ W) (hw : w ≤ w') (hC : C * ℓ₂ ≤ w') :
    ∃ q : ℤ, Reaches n M s₀ (ℓ₂ + ℓ₁) x z w' q ∧ (q₁:ℝ) + v * ℓ₂ - ℓ₂ ≤ q := by
  obtain ⟨V₁,s₁,hV₁⟩ := h₁
  have ed : ((s₀ + ℓ₂ : Time) : ℝ) - s₀ = ℓ₂ := by rw [NNReal.coe_add]; ring
  obtain ⟨q₂,V₂,s₂,hV₂,hq₂⟩ := h₂ z x hz (by rw [sub_self, abs_zero]; exact hW) s₀ (s₀ + ℓ₂) le_rfl
    le_rfl (by rw [ed, one_mul]) (Ioc s₀ (s₀ + ℓ₂)) Ioo_subset_Ioc_self Ioc_subset_Icc_self
  rw [ed, one_mul] at hq₂
  have j := Return.trace_join (show s₀ ≤ s₀ + ℓ₂ from le_self_add)
    (show s₀ + ℓ₂ ≤ s₀ + ℓ₂ + ℓ₁ from le_self_add) (trace_of_segment s₁) (trace_of_segment s₂)
  rw [add_assoc] at j
  refine ⟨q₂ + q₁,⟨V₁ ∪ V₂,segment_of_trace j,?_⟩,by push_cast; linarith⟩
  rintro a (ha | ha)
  · exact (hV₁ ha).trans hw
  · exact (hV₂ ha).trans hC

variable {w k : ℕ}

lemma reaches_carry (H : Twin n n' M M' s₀ (s₀ + ℓ) x w k) {r : ℝ}
    (h : Reaches n M s₀ ℓ x z r q) : Reaches n' M' s₀ ℓ x z r q := by
  obtain ⟨V,hs,hV⟩ := h
  obtain ⟨cs,hr,hU⟩ := trace_of_segment hs
  obtain ⟨S,hS⟩ := used_of_route hr
  obtain ⟨Z,-,-,-,g₁,-,-⟩ := used_carry (s₀ := s₀) (t := s₀ + ℓ) hS le_rfl (fun _ hv => hv.1)
    Subset.rfl Subset.rfl (H.depth x (by simp))
    (H.alike.mono (by rw [sub_self, abs_zero]; linarith) Subset.rfl)
  exact ⟨V,segment_of_trace ⟨cs,route_of_used g₁,hU⟩,hV⟩

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Bits} {α : unitInterval}

/-- The fields of F₁ outside a local set V win, for every end z within d of x. The
bounds hold on every clock space, with one speed v. -/
theorem win_set (h : MarkedClocks α P N B) {s₀ ℓ : Time} {x : ℤ} {w k : ℕ} {v b g d Y : ℝ}
    (hY : 0 < Y) (hl : (ℓ:ℝ) ≤ Y) (hk : 73 * Y ≤ k) {F₁ : Set ClockField} {e₂ : ℝ≥0∞}
    (hF : IsLocal (box (s₀ + ℓ) ℓ x w) F₁)
    (hb : ∀ (Ω' : Type u) [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P']
      (N' : Ω' → Counts) (B' : Ω' → Bits), MarkedClocks α P' N' B' →
        (∀ᵐ ω ∂P', fieldOf (N' ω) (B' ω) ∈ F₁ → ∀ z : ℤ, |(z:ℝ) - x| ≤ d →
          ∃ q : ℤ, Reaches (N' ω) (B' ω) s₀ ℓ x z w q ∧ g ≤ q) ∧
        P' {ω | Exceeds (N' ω) (B' ω) v s₀ ℓ x w (3 * b * ℓ)} ≤ e₂) :
    ∃ V : Set ClockField, IsLocal (box (s₀ + ℓ) ℓ x (w + 4*k)) V ∧
      (∀ (n : Counts) (M : Bits), good n → Quiet n s₀ → fieldOf n M ∈ F₁ \ V →
        (∀ z : ℤ, |(z:ℝ) - x| ≤ d → ∃ q : ℤ, Reaches n M s₀ ℓ x z w q ∧ g ≤ q) ∧
        ¬ Exceeds n M v s₀ ℓ x w (3 * b * ℓ)) ∧
      P {ω | fieldOf (N ω) (B ω) ∈ V} ≤
        e₂ + 2 * (((2*w+1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-Y))) := by
  have has : s₀ ≤ s₀ + ℓ := le_self_add
  have hl' : ((s₀ + ℓ : Time) : ℝ) - s₀ ≤ Y := by rw [NNReal.coe_add]; linarith
  have hwk : (w:ℝ) ≤ w + 4*k := by
    have : (0:ℝ) ≤ k := k.cast_nonneg
    linarith
  have hw : near x w ⊆ near x (w + 4*k) := fun z hz => le_trans (show |(z:ℝ) - x| ≤ w from hz) hwk
  rw [Slab.box_strip] at hF ⊢
  have hF' : IsLocal (strip (near x (w + 4*k)) s₀ (s₀ + ℓ)) F₁ := hF.mono (strip_mono hw)
  obtain ⟨F,hFl,hFn,hFp⟩ := deep_local.{u} has x w k hY hl' hk
  obtain ⟨F',hFl',hFn',hFp'⟩ := deep_local.{_} has x w k hY hl' hk
  let D₀ := ((2*w+1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-Y))
  obtain ⟨T₁,m₁,p₁,c₁⟩ := hull_on.{u} h hF.measurableSet (e := 0)
    (Q := fun n M => ¬ ∀ z : ℤ, |(z:ℝ) - x| ≤ d → ∃ q : ℤ, Reaches n M s₀ ℓ x z w q ∧ g ≤ q) (by
      intro Ω' _ P' _ N' B' h'
      refine le_of_eq (measure_eq_zero_iff_ae_notMem.2 ?_)
      filter_upwards [(hb Ω' P' N' B' h').1] with ω hω g
      exact g.2 (hω g.1))
  obtain ⟨T₂,m₂,p₂,c₂⟩ := field_hull.{u} h (e := e₂ + D₀)
    (Bad := fun n M => Exceeds n M v s₀ ℓ x w (3 * b * ℓ) ∨
      ∃ y : ℤ, |y - x| ≤ w ∧ chain n s₀ k y (Ioc s₀ (s₀ + ℓ))) (by
      intro Ω' _ P' _ N' B' h'
      let E₂ := {ω | Exceeds (N' ω) (B' ω) v s₀ ℓ x w (3 * b * ℓ)}
      let E₃ := {ω | ∃ y : ℤ, |y - x| ≤ w ∧ chain (N' ω) s₀ k y (Ioc s₀ (s₀ + ℓ))}
      change P' (E₂ ∪ E₃) ≤ _
      refine (measure_union_le _ _).trans (add_le_add (hb Ω' P' N' B' h').2 ?_)
      refine (measure_mono_ae ?_).trans (hFp α Ω' P' N' B' h')
      filter_upwards [regular_ae h'.1] with ω hn hω
      obtain ⟨y,hy,hc⟩ := hω
      by_contra g
      exact hFn _ _ hn g y hy hc)
  obtain ⟨D,hDl,hDp,hDc⟩ := local_hull h (near x (w + 4*k)) has (m₁.union m₂)
  refine ⟨D ∪ F',hDl.union hFl',fun n M hn hq hW => ?_,?_⟩
  · have hD : fieldOf n M ∉ D := fun g => hW.2 (.inl g)
    have hdeep := hFn' n M hn.1 fun g => hW.2 (.inr g)
    have hy := field_sites hn.1 M
    have hex : ∃ ω, redraw (near x (w + 4*k)) s₀ (s₀ + ℓ) (clocksOf N B ω) (fieldOf n M) ∉ T₁ ∪ T₂ ∧
        regular (N ω) ∧ ∀ j, ¬ ring (N ω) j s₀ := by
      have g := mt (hDc (fieldOf n M)) hD
      exact ((not_eventually.1 g).and_eventually
        ((regular_ae h.1).and (ae_all_iff.2 fun j => quiet_at h.1 j s₀))).exists
    obtain ⟨ω,hz,hr,hr₀⟩ := hex
    have hx : SitePaths (clocksOf N B ω) := field_sites hr (B ω)
    have H : Twin n _ M _ s₀ (s₀ + ℓ) x w k := redraw_twin (S := near x (w + 4*k)) has hx
      (by rw [clocksOf, countsOf_field hr]; exact hr₀) hn.1 (quiet_ring hq)
      (fun j hj => by
        change |(j:ℝ) - x| ≤ w + 4*k
        exact_mod_cast hj) hdeep
    have hzs := redraw_sites (S := near x (w + 4*k)) has hx hy
    have hzF : redraw (near x (w + 4*k)) s₀ (s₀ + ℓ) (clocksOf N B ω) (fieldOf n M) ∈ F₁ :=
      (hF'.agree (Slab.region_redraw has hx hy)).2 hW.1
    have g₁ := not_not.1 fun g => hz (.inl (c₁ _ hzs hzF g))
    have g₂ := not_or.1 fun g => hz (.inr (c₂ _ hzs g))
    have H' : Twin _ n _ M s₀ (s₀ + ℓ) x w k := ⟨H.bottom',H.bottom,
      fun y hy hc => g₂.2 ⟨y,hy,hc⟩,H.alike.symm⟩
    refine ⟨fun a ha => ?_,fun g => g₂.1 (exceeds_carry H g)⟩
    obtain ⟨q,hq₁,hq₂⟩ := g₁ a ha
    exact ⟨q,reaches_carry H' hq₁,hq₂⟩
  · change P ({ω | clocksOf N B ω ∈ D} ∪ {ω | clocksOf N B ω ∈ F'}) ≤ _
    refine (measure_union_le _ _).trans ?_
    have g₁ : P {ω | clocksOf N B ω ∈ D} ≤ e₂ + D₀ := hDp.trans
      ((measure_union_le _ _).trans ((add_le_add p₁ p₂).trans (by rw [zero_add])))
    refine (add_le_add g₁ (hFp' α Ω P N B h)).trans (le_of_eq ?_)
    change e₂ + D₀ + D₀ = e₂ + 2 * D₀
    ring

end SiteReturn

end TetrominoDeposition.Cell
