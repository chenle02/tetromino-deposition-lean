/-
Le Chen. The set of fields on which one slab has a return with a gain and no path that
exceeds: the test for the return without a local cover of the bad fields. Book, Chapter 15.
-/
module

public import TetrominoDeposition.Cell.FieldHull
public import TetrominoDeposition.Cell.LocalHull
public import TetrominoDeposition.Cell.SlabRedraw
public import TetrominoDeposition.Cell.SlabTests
public import TetrominoDeposition.Cell.SlabTarget
public import TetrominoDeposition.Cell.QuietCut

@[expose] public section
noncomputable section

open Function Set Filter MeasureTheory
open scoped ENNReal Topology

namespace TetrominoDeposition.Cell

open Graphical Competition SpatialTest BoxRedraw Return

universe u

namespace Slab

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Bits} {α : unitInterval} {a s : Time}

/-- The sites within R of x. -/
def near (x : ℤ) (R : ℝ) : Set ℤ := {z | |(z:ℝ) - x| ≤ R}

lemma box_strip (s₀ ℓ : Time) (x : ℤ) (R : ℝ) :
    box (s₀ + ℓ) ℓ x R = strip (near x R) s₀ (s₀ + ℓ) := by
  unfold box strip
  rw [add_tsub_cancel_right]; rfl

lemma strip_mono {S S' : Set ℤ} (h : S ⊆ S') (p : Tag) : strip S a s p ⊆ strip S' a s p :=
  fun _ hv => ⟨h hv.1,hv.2⟩

lemma region_congr {S : Set ℤ} {x y : ClockField}
    (h : ∀ p : Tag, p.1 ∈ S → ∀ u v, a ≤ u → u ≤ v → v ≤ s → x p v - x p u = y p v - y p u) :
    region (strip S a s) x = region (strip S a s) y := by
  funext o
  obtain ⟨p,u,v⟩ := o
  simp only [region]
  split_ifs with c
  · rcases c.1.eq_or_lt with e | e
    · rw [e, Nat.sub_self, Nat.sub_self]
    · have hv := c.2 (right_mem_Ioc.2 e)
      refine h p hv.1 u v ?_ c.1 hv.2.2
      by_contra g
      obtain ⟨t,h₁,h₂⟩ := exists_between (lt_min (not_le.1 g) e)
      exact absurd (c.2 ⟨h₁,(h₂.trans_le (min_le_right _ _)).le⟩).2.1
        (not_lt.2 (h₂.trans_le (min_le_left _ _)).le)
  · rfl

lemma region_redraw {S : Set ℤ} (has : a ≤ s) {x y : ClockField} (hx : SitePaths x)
    (hy : SitePaths y) :
    region (strip S a s) (redraw S a s x y) = region (strip S a s) y :=
  region_congr fun p hp u v h₁ h₂ h₃ => by
    have e₁ := redraw_inside has hx hy hp h₁ (h₂.trans h₃)
    have e₂ := redraw_inside has hx hy hp (h₁.trans h₂) h₃
    have := (hy p).2.1 h₁
    have := (hy p).2.1 h₂
    omega

lemma tally_congr (e : Bool) {b b' : ℕ → Bool} {k : ℕ} (h : ∀ j < k, b j = b' j) :
    tally e b k = tally e b' k := by
  induction k with
  | zero => simp [tally, pick, splitCount, hits]
  | succ k ih =>
    rw [tally_step, tally_step, ih fun j hj => h j (hj.trans k.lt_succ_self), h k k.lt_succ_self]

/-- The field written again from its counts and marks. -/
def reread (x : ClockField) : ClockField := fieldOf (countsOf x) (markOf x)

lemma reread_meas : Measurable reread :=
  Measurable.of_eval fun p =>
    (measurable_pi_apply p.1).comp ((stream_measurable p.2).comp (countsOf_meas.prodMk markOf_meas))

lemma reread_field {n : Counts} (hn : regular n) (b : Bits) : reread (fieldOf n b) = fieldOf n b := by
  funext p t
  change stream p.2 (countsOf (fieldOf n b)) (markOf (fieldOf n b)) p.1 t = stream p.2 n b p.1 t
  rw [countsOf_field hn, stream_repr, stream_repr]
  exact tally_congr p.2 fun j hj => markOf_field hn b hj

/-- A property on the fields of a measurable set, covered as in `field_hull`. -/
theorem hull_on {P : Measure Ω} [IsProbabilityMeasure P] (h : MarkedClocks α P N B)
    {F : Set ClockField} (hF : MeasurableSet F)
    {Q : Counts → Bits → Prop} {e : ℝ≥0∞}
    (hb : ∀ (Ω' : Type u) [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P']
      (N' : Ω' → Counts) (B' : Ω' → Bits), MarkedClocks α P' N' B' →
        P' {ω | fieldOf (N' ω) (B' ω) ∈ F ∧ Q (N' ω) (B' ω)} ≤ e) :
    ∃ T : Set ClockField, MeasurableSet T ∧ P {ω | clocksOf N B ω ∈ T} ≤ e ∧
      ∀ x, SitePaths x → x ∈ F → Q (countsOf x) (markOf x) → x ∈ T := by
  obtain ⟨T,hT,hP,hc⟩ := field_hull.{u} h (Bad := fun n b => fieldOf n b ∈ F ∧ Q n b) hb
  let Δ : Set ClockField := F \ reread ⁻¹' F
  refine ⟨T ∪ Δ,hT.union (hF.diff (reread_meas hF)),?_,fun x hx hxF hQ => ?_⟩
  · refine (measure_mono_ae ?_).trans hP
    filter_upwards [regular_ae h.1] with ω hn hω
    rcases hω with hω | hω
    · exact hω
    · exact absurd (show reread (clocksOf N B ω) ∈ F by
        rw [clocksOf, reread_field hn]; exact hω.1) hω.2
  · by_cases g : reread x ∈ F
    · exact .inl (hc x hx ⟨g,hQ⟩)
    · exact .inr ⟨hxF,g⟩

/-- The chains from the sites within w of x, tested on the clocks of the slab. -/
theorem deep_local (hac : a ≤ s) (x : ℤ) (w k : ℕ) {Y : ℝ} (hY : 0 < Y) (hl : (s:ℝ) - a ≤ Y)
    (hk : 73 * Y ≤ k) :
    ∃ F : Set ClockField, IsLocal (strip (near x (w + 4*k)) a s) F ∧
      (∀ n b, regular n → fieldOf n b ∉ F → ∀ y : ℤ, |y - x| ≤ w → ¬ chain n a k y (Ioc a s)) ∧
      ∀ (α : unitInterval) (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω)
        [IsProbabilityMeasure P] (N : Ω → Counts) (B : Ω → Bits), MarkedClocks α P N B →
        P {ω | fieldOf (N ω) (B ω) ∈ F} ≤ ((2*w+1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-Y)) := by
  let S := Finset.Icc (x - w) (x + w)
  let Λ := Finset.Icc (x - w - 4*(k:ℤ)) (x + w + 4*k)
  have hA : ∀ p : Tag, p.1 ∈ Λ → Ioc a s ⊆ strip (near x (w + 4*k)) a s p := by
    intro p hp v hv
    rw [Finset.mem_Icc] at hp
    have a₁ : (x:ℝ) - w - 4*k ≤ p.1 := by exact_mod_cast hp.1
    have a₂ : (p.1:ℝ) ≤ x + w + 4*k := by exact_mod_cast hp.2
    have a₃ : |(p.1:ℝ) - x| ≤ (w:ℝ) + 4*k := abs_le.2 ⟨by linarith,by linarith⟩
    exact ⟨a₃,hv⟩
  have hΛ : ∀ i ∈ S, Finset.Icc (i - 4*(k:ℤ)) (i + 4*k) ⊆ Λ := by
    intro i hi
    have := Finset.mem_Icc.1 hi
    exact Finset.Icc_subset_Icc (by omega) (by omega)
  refine ⟨deepSet S k a s Λ (strip (near x (w + 4*k)) a s),deepSet_local _ _ _ _ _ _,
    fun n b hn hF y hy hc => ?_,fun α Ω _ P _ N B h => ?_⟩
  · obtain ⟨L,hL,-⟩ := schedule_exists hn a s Λ
    have hy' : y ∈ S := Finset.mem_Icc.2 (by have := abs_le.1 hy; omega)
    refine hF ⟨y,hy',?_⟩
    rw [word_read hn b hac hA hL]
    exact (depth_word hn b hL (hΛ y hy')).1 hc
  · refine (deepSet_prob h hac hA hΛ hl hY hk).trans (le_of_eq ?_)
    congr 2
    simp only [S, Int.card_Icc]; omega

lemma quiet_ring {n : Counts} (h : Quiet n a) (j : ℤ) : ¬ ring n j a := by
  rintro ⟨h0,hj⟩
  have : (𝓝[<] a).NeBot := nhdsLT_neBot_of_exists_lt ⟨0,h0⟩
  have e : leftLim (n j) a = n j a :=
    leftLim_eq_of_tendsto (tendsto_const_nhds.congr' ((h j).mono fun _ e => e.symm))
  exact absurd hj (by rw [e]; exact lt_irrefl _)

/-- The fields of F₁ outside a local set V win. The bounds hold on every clock
space, with one speed v. -/
theorem win_set (h : MarkedClocks α P N B) {s₀ ℓ : Time} {x : ℤ} {w k : ℕ} {v b Y : ℝ}
    (hY : 0 < Y) (hl : (ℓ:ℝ) ≤ Y) (hk : 73 * Y ≤ k) {F₁ : Set ClockField} {e₁ e₂ : ℝ≥0∞}
    (hF : IsLocal (box (s₀ + ℓ) ℓ x w) F₁)
    (hb : ∀ (Ω' : Type u) [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P']
      (N' : Ω' → Counts) (B' : Ω' → Bits), MarkedClocks α P' N' B' →
        (∀ᵐ ω ∂P', fieldOf (N' ω) (B' ω) ∈ F₁ →
          ∃ q : ℤ, Returns (N' ω) (B' ω) s₀ ℓ x w q ∧ (v + b) * ℓ ≤ q) ∧
        P' {ω | ExceedsTwice (N' ω) (B' ω) v s₀ ℓ x w (0.995 * b * ℓ)} ≤ e₁ ∧
        P' {ω | Exceeds (N' ω) (B' ω) v s₀ ℓ x w (3 * b * ℓ)} ≤ e₂) :
    ∃ V : Set ClockField, IsLocal (box (s₀ + ℓ) ℓ x (w + 4*k)) V ∧
      (∀ (n : Counts) (M : Bits), good n → Quiet n s₀ → fieldOf n M ∈ F₁ \ V →
        (∃ q : ℤ, Returns n M s₀ ℓ x w q ∧ (v + b) * ℓ ≤ q) ∧
        ¬ Exceeds n M v s₀ ℓ x w (3 * b * ℓ) ∧
        ¬ ExceedsTwice n M v s₀ ℓ x w (0.995 * b * ℓ)) ∧
      P {ω | fieldOf (N ω) (B ω) ∈ V} ≤
        e₁ + e₂ + 2 * (((2*w+1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-Y))) := by
  have has : s₀ ≤ s₀ + ℓ := le_self_add
  have hl' : ((s₀ + ℓ : Time) : ℝ) - s₀ ≤ Y := by rw [NNReal.coe_add]; linarith
  have hwk : (w:ℝ) ≤ w + 4*k := by
    have : (0:ℝ) ≤ k := k.cast_nonneg
    linarith
  have hw : near x w ⊆ near x (w + 4*k) := fun z hz => le_trans (show |(z:ℝ) - x| ≤ w from hz) hwk
  rw [box_strip] at hF ⊢
  have hF' : IsLocal (strip (near x (w + 4*k)) s₀ (s₀ + ℓ)) F₁ := hF.mono (strip_mono hw)
  obtain ⟨F,hFl,hFn,hFp⟩ := deep_local.{u} has x w k hY hl' hk
  obtain ⟨F',hFl',hFn',hFp'⟩ := deep_local.{_} has x w k hY hl' hk
  let d := ((2*w+1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-Y))
  obtain ⟨T₁,m₁,p₁,c₁⟩ := hull_on.{u} h hF.measurableSet (e := 0)
    (Q := fun n M => ¬ ∃ q : ℤ, Returns n M s₀ ℓ x w q ∧ (v + b) * ℓ ≤ q) (by
      intro Ω' _ P' _ N' B' h'
      refine le_of_eq (measure_eq_zero_iff_ae_notMem.2 ?_)
      filter_upwards [(hb Ω' P' N' B' h').1] with ω hω g
      exact g.2 (hω g.1))
  obtain ⟨T₂,m₂,p₂,c₂⟩ := field_hull.{u} h (e := e₁ + e₂ + d)
    (Bad := fun n M => (ExceedsTwice n M v s₀ ℓ x w (0.995 * b * ℓ) ∨
      Exceeds n M v s₀ ℓ x w (3 * b * ℓ)) ∨
      ∃ y : ℤ, |y - x| ≤ w ∧ chain n s₀ k y (Ioc s₀ (s₀ + ℓ))) (by
      intro Ω' _ P' _ N' B' h'
      let E₁ := {ω | ExceedsTwice (N' ω) (B' ω) v s₀ ℓ x w (0.995 * b * ℓ)}
      let E₂ := {ω | Exceeds (N' ω) (B' ω) v s₀ ℓ x w (3 * b * ℓ)}
      let E₃ := {ω | ∃ y : ℤ, |y - x| ≤ w ∧ chain (N' ω) s₀ k y (Ioc s₀ (s₀ + ℓ))}
      change P' ((E₁ ∪ E₂) ∪ E₃) ≤ _
      refine (measure_union_le _ _).trans (add_le_add ((measure_union_le _ _).trans
        (add_le_add (hb Ω' P' N' B' h').2.1 (hb Ω' P' N' B' h').2.2)) ?_)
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
      (hF'.agree (region_redraw has hx hy)).2 hW.1
    have g₁ := not_not.1 fun g => hz (.inl (c₁ _ hzs hzF g))
    have g₂ := not_or.1 fun g => hz (.inr (c₂ _ hzs g))
    have g₃ := not_or.1 g₂.1
    have H' : Twin _ n _ M s₀ (s₀ + ℓ) x w k := ⟨H.bottom',H.bottom,
      fun y hy hc => g₂.2 ⟨y,hy,hc⟩,H.alike.symm⟩
    refine ⟨?_,fun g => g₃.2 (exceeds_carry H g),
      fun g => g₃.1 (twice_carry (counts_mono hzs) H g)⟩
    obtain ⟨q,hq₁,hq₂⟩ := g₁
    exact ⟨q,returns_carry H' hq₁,hq₂⟩
  · change P ({ω | clocksOf N B ω ∈ D} ∪ {ω | clocksOf N B ω ∈ F'}) ≤ _
    refine (measure_union_le _ _).trans ?_
    have g₁ : P {ω | clocksOf N B ω ∈ D} ≤ e₁ + e₂ + d := hDp.trans
      ((measure_union_le _ _).trans ((add_le_add p₁ p₂).trans (by rw [zero_add])))
    refine (add_le_add g₁ (hFp' α Ω P N B h)).trans (le_of_eq ?_)
    change e₁ + e₂ + d + d = e₁ + e₂ + 2 * d
    ring

end Slab

end TetrominoDeposition.Cell
