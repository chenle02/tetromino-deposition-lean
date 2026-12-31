/-
Le Chen. The variance of a function of m intervals is at most the sum of the mean squares
of its positive decreases when one interval is replaced. The proof exchanges the interval
between two independent samples, in place of the martingale at the cited lines. Book, Chapter
16.
-/
module

public import TetrominoDeposition.Cell.NestedTape
public import TetrominoDeposition.Cell.FilmRefresh
public import TetrominoDeposition.Cell.FilmShift

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set

namespace TetrominoDeposition.Shells.Tilted

open Graphical
open Cell Cell.Chord

section Abstract

variable {Θ : Type*} [MeasurableSpace Θ] {μ : Measure Θ}

/-- H runs from one copy to an independent one. The map τ i exchanges step i. -/
lemma exchange_sum [IsFiniteMeasure μ] {m : ℕ} {Z : Θ → ℝ} {H : ℕ → Θ → ℝ} {τ : ℕ → Θ → Θ}
    (hZ : MemLp Z 2 μ) (hH : ∀ i ≤ m, MemLp (H i) 2 μ)
    (hτ : ∀ i < m, MeasurePreserving (τ i) μ μ)
    (h₁ : ∀ i < m, ∀ p, H i (τ i p) = H (i+1) p) (h₂ : ∀ i < m, ∀ p, H (i+1) (τ i p) = H i p)
    (h₃ : ∀ i < m, ∀ p, Z (τ i (τ i p)) = Z p)
    (hs : ∀ i < m, ∫ p, (H i p-H (i+1) p)^2 ∂μ = ∫ p, (Z p-Z (τ i p))^2 ∂μ) :
    ∫ p, Z p*(H 0 p-H m p) ∂μ ≤
      ∑ i ∈ Finset.range m, ∫ p, max 0 (Z p-Z (τ i p))^2 ∂μ := by
  have hd : ∀ i < m, MemLp (fun p => H i p-H (i+1) p) 2 μ := fun i hi =>
    (hH i hi.le).sub (hH (i+1) hi)
  have hi₁ : ∀ i < m, Integrable (fun p => Z p*(H i p-H (i+1) p)) μ := fun i hi =>
    hZ.integrable_mul (hd i hi)
  have e : ∫ p, Z p*(H 0 p-H m p) ∂μ =
      ∑ i ∈ Finset.range m, ∫ p, Z p*(H i p-H (i+1) p) ∂μ := by
    rw [← integral_finsetSum _ fun i hi => hi₁ i (Finset.mem_range.mp hi)]
    congr 1
    funext p
    rw [← Finset.mul_sum,Finset.sum_range_sub' (fun i => H i p)]
  rw [e]
  refine Finset.sum_le_sum fun i hi => ?_
  have hi := Finset.mem_range.mp hi
  have hZ' : MemLp (fun p => Z (τ i p)) 2 μ := hZ.comp_measurePreserving (hτ i hi)
  have hD : MemLp (fun p => Z p-Z (τ i p)) 2 μ := hZ.sub hZ'
  have move : ∀ g : Θ → ℝ, AEStronglyMeasurable g μ → ∫ p, g (τ i p) ∂μ = ∫ p, g p ∂μ := by
    intro g hg
    have := integral_map (hτ i hi).measurable.aemeasurable (f := g) (by rwa [(hτ i hi).map_eq])
    rw [(hτ i hi).map_eq] at this
    exact this.symm
  -- exchange the interval in the product
  have e₁ : ∫ p, Z p*(H i p-H (i+1) p) ∂μ = -∫ p, Z (τ i p)*(H i p-H (i+1) p) ∂μ := by
    rw [← move _ (hi₁ i hi).aestronglyMeasurable,← integral_neg]
    congr 1
    funext p
    rw [h₁ i hi,h₂ i hi]
    ring
  have hi₂ : Integrable (fun p => Z (τ i p)*(H i p-H (i+1) p)) μ := hZ'.integrable_mul (hd i hi)
  have e₂ : ∫ p, Z p*(H i p-H (i+1) p) ∂μ =
      1/2*∫ p, (Z p-Z (τ i p))*(H i p-H (i+1) p) ∂μ := by
    have : ∫ p, (Z p-Z (τ i p))*(H i p-H (i+1) p) ∂μ =
        ∫ p, Z p*(H i p-H (i+1) p) ∂μ-∫ p, Z (τ i p)*(H i p-H (i+1) p) ∂μ := by
      rw [← integral_sub (hi₁ i hi) hi₂]
      congr 1
      funext p
      ring
    linarith
  have hq₁ := hD.integrable_sq
  have hq₂ := (hd i hi).integrable_sq
  have e₃ : ∫ p, (Z p-Z (τ i p))*(H i p-H (i+1) p) ∂μ ≤ ∫ p, (Z p-Z (τ i p))^2 ∂μ := by
    have h₄ : ∫ p, (Z p-Z (τ i p))*(H i p-H (i+1) p) ∂μ ≤
        ∫ p, (1/2*(Z p-Z (τ i p))^2+1/2*(H i p-H (i+1) p)^2) ∂μ := by
      refine integral_mono (hD.integrable_mul (hd i hi))
        ((hq₁.const_mul _).add (hq₂.const_mul _)) fun p => ?_
      have := sq_nonneg (Z p-Z (τ i p)-(H i p-H (i+1) p))
      change (Z p-Z (τ i p))*(H i p-H (i+1) p) ≤ _
      linarith
    rw [integral_add (hq₁.const_mul _) (hq₂.const_mul _),integral_const_mul,integral_const_mul,
      hs i hi] at h₄
    linarith
  -- the two signs of the difference
  have hm : ∀ {g : Θ → ℝ}, MemLp g 2 μ → Integrable (fun p => max 0 (g p)^2) μ := fun {g} hg => by
    refine hg.integrable_sq.mono' ((aestronglyMeasurable_const.sup hg.aestronglyMeasurable).pow 2)
      (Filter.Eventually.of_forall fun p => ?_)
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    rcases le_total 0 (g p) with h|h
    · rw [max_eq_right h]
    · rw [max_eq_left h]
      nlinarith [sq_nonneg (g p)]
  have hD' : MemLp (fun p => Z (τ i p)-Z p) 2 μ := hZ'.sub hZ
  have e₄ : ∫ p, max 0 (Z (τ i p)-Z p)^2 ∂μ = ∫ p, max 0 (Z p-Z (τ i p))^2 ∂μ := by
    rw [← move _ (hm hD).aestronglyMeasurable]
    congr 1
    funext p
    rw [h₃ i hi]
  have e₅ : ∫ p, (Z p-Z (τ i p))^2 ∂μ = 2*∫ p, max 0 (Z p-Z (τ i p))^2 ∂μ := by
    rw [two_mul]
    conv_rhs => rw [← e₄]
    rw [e₄]
    nth_rewrite 2 [← e₄]
    rw [← integral_add (hm hD) (hm hD')]
    congr 1
    funext p
    rcases le_total (Z p) (Z (τ i p)) with h|h
    · rw [max_eq_left (by linarith),max_eq_right (by linarith)]
      ring
    · rw [max_eq_right (by linarith),max_eq_left (by linarith)]
      ring
  rw [e₂]
  linarith

end Abstract

/-- Replace the interval (t,t+s] of f by the same interval of g. -/
def renew (t s : Time) (f g : Film) : Film := refresh t s f (late t g)

/-- The first t from g, the rest from f. -/
def blend (t : Time) (p : Film × Film) : Film := attachFilm t p.2 (late t p.1)

/-- Exchange the interval (t,t+s] of two films. -/
def trade (t s : Time) (p : Film × Film) : Film × Film := (renew t s p.1 p.2,renew t s p.2 p.1)

variable {α : unitInterval} {ρ : Measure Film} [IsProbabilityMeasure ρ]

lemma trade_mp (hc : MarkedClocks α ρ frames flags) (t s : Time) :
    MeasurePreserving (trade t s) (ρ.prod ρ) (ρ.prod ρ) := by
  let A := pastLaw ρ t
  have hb := pair_by_side A ρ A ρ
  have he := (pair_by_side A A ρ ρ).comp
    (((MeasurePreserving.id (A.prod A)).prod (swap_initial_mp hc s)).comp hb)
  have h := ((stitch_mp hc t).prod (stitch_mp hc t)).comp
    (he.comp ((split_film hc t).prod (split_film hc t)))
  convert h using 1
  funext p
  refine Prod.ext ?_ ?_
  · change refresh t s p.1 (late t p.2) = attachFilm t (early t p.1)
      (attachFilm s (late t p.2) (late s (late t p.1)))
    rw [attach_early,late_add]
    rfl
  · change refresh t s p.2 (late t p.1) = attachFilm t (early t p.2)
      (attachFilm s (late t p.1) (late s (late t p.2)))
    rw [attach_early,late_add]
    rfl

lemma renew_mp (hc : MarkedClocks α ρ frames flags) (t s : Time) :
    MeasurePreserving (fun p : Film × Film => renew t s p.1 p.2) (ρ.prod ρ) ρ :=
  measurePreserving_fst.comp (trade_mp hc t s)

lemma blend_mp (hc : MarkedClocks α ρ frames flags) (t : Time) :
    MeasurePreserving (blend t) (ρ.prod ρ) ρ :=
  measurePreserving_fst.comp (swap_initial_mp hc t)

lemma late_renew (t s : Time) (f g : Film) :
    late t (renew t s f g) = attachFilm s (late t g) (late (t+s) f) := late_attach _ _ _

lemma renew_twice (t s : Time) (f g : Film) :
    renew t s (renew t s f g) (renew t s g f) = f := by
  rw [renew,late_renew,renew,refresh_overwrite,refresh]
  rw [← attach_early s (attachFilm s (late t f) _),early_attach,attach_early,← late_add,
    attach_late,attach_late]

lemma blend_trade (t s : Time) (p : Film × Film) :
    blend t (trade t s p) = blend (t+s) p := by
  change attachFilm t (renew t s p.2 p.1) (late t (renew t s p.1 p.2)) =
    attachFilm (t+s) p.2 (late (t+s) p.1)
  rw [late_renew,attach_refine,← attach_early t (renew t s p.2 p.1)]
  rw [show early t (renew t s p.2 p.1) = early t p.2 from refresh_early _ _ _ _,attach_early]

lemma trade_twice (t s : Time) (p : Film × Film) : trade t s (trade t s p) = p :=
  Prod.ext (renew_twice t s p.1 p.2) (renew_twice t s p.2 p.1)

lemma blend_trade' (t s : Time) (p : Film × Film) :
    blend (t+s) (trade t s p) = blend t p := by
  rw [← blend_trade,trade_twice]

/-- After the exchange of the first t, one more interval is a renewal. -/
lemma renew_swap (t s : Time) (p : Film × Film) :
    renew t s (swapInitial t p).1 (swapInitial t p).2 = blend (t+s) p := by
  change refresh t s (attachFilm t p.2 (late t p.1)) (late t (attachFilm t p.1 (late t p.2))) =
    attachFilm (t+s) p.2 (late (t+s) p.1)
  rw [late_attach,refresh,← late_add,late_attach,late_add,attach_refine,
    ← attach_early t (attachFilm t p.2 _),early_attach,attach_early]

/-- The variance step. Almost surely Z reads only the first m r of the film. -/
theorem variance_exchange (hc : MarkedClocks α ρ frames flags) {Z : Film → ℝ} (hZ : MemLp Z 2 ρ)
    (m : ℕ) (r : Time) (hr : ∀ᵐ p ∂(ρ.prod ρ), Z (blend (m*r) p) = Z p.2) :
    variance Z ρ ≤ ∑ i ∈ Finset.range m,
      ∫ p, max 0 (Z p.1-Z (renew (i*r) r p.1 p.2))^2 ∂(ρ.prod ρ) := by
  have next : ∀ i : ℕ, ((i+1:ℕ):Time)*r = i*r+r := fun i => by push_cast; ring
  have hZ₁ : MemLp (fun p : Film × Film => Z p.1) 2 (ρ.prod ρ) :=
    hZ.comp_measurePreserving measurePreserving_fst
  have hZ₂ : MemLp (fun p : Film × Film => Z p.2) 2 (ρ.prod ρ) :=
    hZ.comp_measurePreserving measurePreserving_snd
  have h := exchange_sum (μ := ρ.prod ρ) (m := m) (Z := fun p => Z p.1)
    (H := fun i p => Z (blend (i*r) p)) (τ := fun i => trade (i*r) r) hZ₁
    (fun i _ => hZ.comp_measurePreserving (blend_mp hc _)) (fun i _ => trade_mp hc _ _)
    (fun i _ p => by rw [blend_trade,next]) (fun i _ p => by rw [next,blend_trade'])
    (fun i _ p => by rw [trade_twice]) (fun i _ => ?_)
  swap
  · have hg : AEStronglyMeasurable
        (fun p : Film × Film => (Z p.1-Z (renew (i*r) r p.1 p.2))^2) (ρ.prod ρ) :=
      (hZ₁.aestronglyMeasurable.sub
        (hZ.aestronglyMeasurable.comp_measurePreserving (renew_mp hc _ _))).pow 2
    have hs := swap_initial_mp hc (i*r)
    have e := integral_map hs.measurable.aemeasurable (by rwa [hs.map_eq])
      (f := fun p : Film × Film => (Z p.1-Z (renew (i*r) r p.1 p.2))^2)
    rw [hs.map_eq] at e
    refine Eq.trans ?_ e.symm
    congr 1
    funext p
    rw [renew_swap,next]
    rfl
  refine le_trans (le_of_eq ?_) h
  have e₀ : ∀ p : Film × Film, Z (blend ((0:ℕ)*r) p) = Z p.1 := fun p => by
    rw [Nat.cast_zero,zero_mul]
    congr 1
    change attachFilm 0 p.2 (late 0 p.1) = p.1
    rw [attach_origin,late_zero]
  have e₁ : ∫ p : Film × Film, Z p.1*(Z (blend ((0:ℕ)*r) p)-Z (blend (m*r) p)) ∂(ρ.prod ρ) =
      ∫ p : Film × Film, Z p.1*(Z p.1-Z p.2) ∂(ρ.prod ρ) := by
    refine integral_congr_ae ?_
    filter_upwards [hr] with p hp
    rw [e₀,hp]
  rw [e₁]
  have hi := hZ.integrable (by norm_num)
  have e₂ : ∫ p : Film × Film, Z p.1*(Z p.1-Z p.2) ∂(ρ.prod ρ) =
      ∫ p : Film × Film, Z p.1^2 ∂(ρ.prod ρ)-∫ p : Film × Film, Z p.1*Z p.2 ∂(ρ.prod ρ) := by
    have hm : Integrable (fun p : Film × Film => Z p.1*Z p.2) (ρ.prod ρ) :=
      hZ₁.integrable_mul hZ₂
    rw [← integral_sub hZ₁.integrable_sq hm]
    congr 1
    funext p
    ring
  rw [e₂,integral_prod_mul,variance_eq_sub hZ,
    integral_fun_fst (μ := ρ) (ν := ρ) (fun f => Z f^2)]
  simp only [Pi.pow_apply,probReal_univ,one_smul]
  ring

end TetrominoDeposition.Shells.Tilted
