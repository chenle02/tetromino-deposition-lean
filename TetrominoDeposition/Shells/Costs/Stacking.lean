/-
Le Chen. Independent choices placed one after another on one axis. Book, Chapter 16
(L:tt-bins, the middle part).
-/
module

public import TetrominoDeposition.Shells.Tilted.Cut
public import TetrominoDeposition.Shells.Tilted.Renew
public import TetrominoDeposition.Shells.Interior.SpatialValid
public import TetrominoDeposition.Shells.LineInput.Closure
public import TetrominoDeposition.Cell.ElapsedRings
public import TetrominoDeposition.Cell.WindCommute

@[expose] public section
noncomputable section

open MeasureTheory Set Function

namespace TetrominoDeposition.Shells.Costs

open Cell (AxisZ RecordZ)
open Cell.Chord
open Graphical (Counts Time regular ring)
open Diameter PassageAgreement Tilted

variable {α : unitInterval} {ρ : Measure Film} [IsProbabilityMeasure ρ]

/-- One film on both halves of the axis. Only the past is read. -/
def twin (f : Film) : AxisZ :=
  axis (frames f) (flags f) (Cell.stored frames flags f)

lemma twin_regular {f : Film} (h : regular (frames f)) : RegularAxis (twin f) :=
  ⟨_,_,_,_,h,h,rfl⟩

lemma twin_cutting {f : Film} (h : regular (frames f)) : Cutting (twin f) :=
  (cuttingPlanarity _ (twin_regular h)).1

/-- The past before -a, read from the later part of the film. -/
lemma twin_late {f : Film} {a r : Time} (h : regular (frames f))
    (h' : regular (frames (late a f))) (hr : 0 < r) (z : Cell.Tag) :
    Launch (twin (late a f)) (-(r:ℝ)) z ↔ Launch (twin f) (-((a+r:Time):ℝ)) z := by
  obtain ⟨i,e⟩ := z
  refine (launch_iff h' e).trans (Iff.trans ?_ (launch_iff h e).symm)
  change ring (Cell.elapsed a (frames f)) i r ∧
    flags f (i,frames f i a+leftLim (Cell.elapsed a (frames f) i) r) = e ↔ _
  rw [Cell.elapsed_ring h hr,Cell.elapsed_left h hr]

/-- Shifting a film shifts a path. -/
lemma twin_roll {f : Film} {t u : ℝ} {p : History} (k : ℤ) (h : panel u t (twin f) p) :
    panel u t (twin (roll k f)) (Interior.shiftPath (-k) p) :=
  (Interior.shift_across (-k)).mpr h

/-- A path over n blocks from the site x, with given displacement and cost. -/
def Stacked (w : ℝ) (t : Time) (n : ℕ) (f : Film) (x : ℤ) (d : ℤ) (c : ℝ) : Prop :=
  ∃ p : History, panel (-(n*t)) (n*t) (twin f) p ∧ p.start = x ∧ p.displacement = d ∧
    p.cost w = c

/-- Put a block before the present, after n blocks. -/
lemma stack_one {w : ℝ} {t : Time} (ht : 0 < t) {n : ℕ} {g f : Film} {d d' : ℤ} {c c' : ℝ}
    (hF : regular (frames (attachFilm t (roll d g) f))) (hf : regular (frames f))
    (hg : regular (frames (roll d g))) (h : Stacked w t n f 0 d c)
    (h' : Stacked w t 1 g 0 d' c') :
    Stacked w t (n+1) (attachFilm t (roll d g) f) 0 (d+d') (c+c') := by
  let F := attachFilm t (roll d g) f
  have ht₀ : (0:ℝ) < t := ht
  have hn : (0:ℝ) ≤ n*t := by positivity
  obtain ⟨p,hp,hs,hd,hc⟩ := h
  obtain ⟨q,hq,hs',hd',hc'⟩ := h'
  have eL : late t F = f := late_attach _ _ _
  have hL : ∀ s ∈ Ico (0:ℝ) (n*t), ∀ z,
      Launch (twin f) (-(n*t)+s) z ↔ Launch (twin F) (-(n*t)-t+s) z := by
    intro s hs z
    let r : Time := ⟨n*t-s,by linarith [hs.2]⟩
    have hr : 0 < r := by rw [← NNReal.coe_pos]; change 0 < n*t-s; linarith [hs.2]
    have := twin_late (f := F) (a := t) hF (by rw [eL]; exact hf) hr z
    rw [eL] at this
    have e₁ : -((r:Time):ℝ) = -(n*t)+s := by change -((n:ℝ)*t-s) = _; ring
    have e₂ : -((t+r:Time):ℝ) = -(n*t)-t+s := by
      push_cast; change -((t:ℝ)+(n*t-s)) = _; ring
    rwa [e₁,e₂] at this
  obtain ⟨p₁,hp₁,a₁,a₂,-,a₃,-⟩ := panelShift _ _ _ _ _ hn hL p hp
  have hU : ∀ s ∈ Ico (0:ℝ) ((1:ℕ)*t), ∀ z,
      Launch (twin (roll d g)) (-((1:ℕ)*t)+s) z ↔ Launch (twin F) (-(t:ℝ)+s) z := by
    intro s hs z
    let r : Time := ⟨t-s,by have := hs.2; push_cast at this; linarith⟩
    have hr : r ≤ t := by rw [← NNReal.coe_le_coe]; change (t:ℝ)-s ≤ t; linarith [hs.1]
    have := early_launch (u := Cell.stored frames flags F)
      (u' := Cell.stored frames flags (roll d g)) hF hg (early_attach t (roll d g) f) hr z
    have e₁ : -((r:Time):ℝ) = -(t:ℝ)+s := by change -((t:ℝ)-s) = _; ring
    have e₂ : -(((1:ℕ):ℝ)*t)+s = -(t:ℝ)+s := by push_cast; ring
    rw [e₁] at this
    rw [e₂]
    exact this.symm
  obtain ⟨q₁,hq₁,b₁,b₂,-,b₃,-⟩ := panelShift _ _ _ _ _ (by positivity) hU _ (twin_roll d hq)
  have hp₂ : p₁.Across (twin F) none (before (-(((n+1:ℕ):ℝ)*t))) (before (-(t:ℝ))) := by
    have := hp₁
    unfold panel at this
    convert this using 2 <;> push_cast <;> ring
  have hq₂ : q₁.Across (twin F) none (before (-(t:ℝ))) (before 0) := by
    have := hq₁
    unfold panel at this
    convert this using 2; push_cast; ring
  have e₀ : p.finish = d := by
    have := hd; rw [History.displacement,hs,sub_zero] at this; exact this
  have e₁ : q₁.start = d := by
    rw [b₁]; change q.start - -d = d; rw [hs']; ring
  have e₂ : q₁.finish = d+d' := by
    have := hd'
    rw [History.displacement,hs',sub_zero] at this
    rw [b₂,Interior.shift_finish,this]; ring
  have cF := twin_cutting hF
  obtain ⟨j₁,j₂⟩ := splice_two cF hp₂ hq₂ (by rw [a₂,e₀,e₁])
  have j₃ : panel (-(((n+1:ℕ):ℝ)*t)) (((n+1:ℕ):ℝ)*t) (twin F) (p₁.join q₁) := by
    unfold panel; rw [neg_add_cancel]; exact j₁
  refine ⟨p₁.join q₁,j₃,a₁.trans hs,?_,?_⟩
  · rw [History.displacement,j₂,e₂,show (p₁.join q₁).start = 0 from a₁.trans hs,sub_zero]
  · have r₁ := cost_panel (w := w) hp
    have r₂ := cost_panel (w := w) hq
    rw [cost_panel j₃,splice_join_reward,a₃,b₃,Interior.shift_reward,← hc,← hc',r₁,r₂]
    push_cast; ring

/-- The later part of a film and its first part, continued by a second film, are
independent. -/
lemma cut_law (hc : MarkedClocks α ρ frames flags) (t : Time) :
    MeasurePreserving (fun p : Film × Film => (late t p.1,attachFilm t p.1 (late t p.2)))
      (ρ.prod ρ) (ρ.prod ρ) := by
  have h := ((late_mp hc t).prod (MeasurePreserving.id ρ)).comp (swap_film_mp hc 0 t)
  convert h using 1
  funext p
  change _ = (late t (refresh 0 t p.1 p.2),attachFilm t (late 0 p.1) (late t p.2))
  have h₀ : late 0 p.1 = p.1 := by
    have := attach_late 0 p.1
    rwa [attach_origin] at this
  rw [refresh,attach_origin,late_attach,zero_add,h₀]

/-- One film is read as independent choices, each from the site reached before it.
The sites are removed by a shift, and auxiliary films continue each piece. -/
theorem stack_law (hc : MarkedClocks α ρ frames flags) {w : ℝ} {t : Time} (ht : 0 < t)
    {d : Bool → Film → ℤ} (hd : ∀ i, Measurable (d i)) {c : Bool → Film → ℝ}
    (h : ∀ i, ∀ᵐ g ∂ρ, Stacked w t 1 g 0 (d i g) (c i g)) (n : ℕ) :
    ∀ σ : Fin (n+1) → Bool, ∃ (Θ : Type) (_ : MeasurableSpace Θ) (ν : Measure Θ)
      (_ : IsProbabilityMeasure ν) (R : Film × Θ → Fin (n+1) → Film),
      MeasurePreserving R (ρ.prod ν) (Measure.pi fun _ => ρ) ∧
        ∀ᵐ ω ∂ρ.prod ν, Stacked w t (n+1) ω.1 0
          (∑ i, d (σ i) (R ω i)) (∑ i, c (σ i) (R ω i)) := by
  have hreg : ∀ᵐ g ∂ρ, regular (frames g) := (film_ready hc).mono fun g hg => hg.1.1
  induction n with
  | zero =>
    intro σ
    have h₁ := ((measurePreserving_funUnique ρ (Fin 1)).symm _).comp
      (measurePreserving_fst (μ := ρ) (ν := Measure.dirac ()))
    refine ⟨Unit,inferInstance,Measure.dirac (),inferInstance,_,h₁,?_⟩
    filter_upwards [(measurePreserving_fst (μ := ρ)
      (ν := Measure.dirac ())).quasiMeasurePreserving.ae (h (σ 0))] with ω hω
    simpa using hω
  | succ n ih =>
    intro σ
    obtain ⟨Θ,_,ν,_,R,hR,hs⟩ := ih fun i => σ i.succ
    let D : (Fin (n+1) → Film) → ℤ := fun θ => ∑ i, d (σ i.succ) (θ i)
    have mD : Measurable D := Finset.measurable_sum _ fun i _ =>
      (hd _).comp (measurable_pi_apply i)
    have mR : Measurable (uncurry fun (p : Film × Θ) g => roll (-D (R p)) g) := by
      have h₁ : Measurable fun p : ℤ × Film => roll p.1 p.2 :=
        measurable_from_prod_countable_right fun k => roll_meas k
      exact h₁.comp (((mD.comp hR.measurable).neg.comp measurable_fst).prodMk measurable_snd)
    -- the later part with its auxiliary films, and the first part
    let E : Film × (Film × Θ) → (Film × Θ) × Film :=
      fun ω => ((late t ω.1,ω.2.2),attachFilm t ω.1 (late t ω.2.1))
    have hE : MeasurePreserving E (ρ.prod (ρ.prod ν)) ((ρ.prod ν).prod ρ) := by
      have h₁ := ((cut_law hc t).prod (MeasurePreserving.id ν)).comp (Cell.left_assoc ρ ρ ν)
      have h₂ := ((MeasurePreserving.id ρ).prod (Measure.measurePreserving_swap
        (μ := ρ) (ν := ν))).comp (measurePreserving_prodAssoc ρ ρ ν)
      exact (Cell.left_assoc ρ ν ρ).comp (h₂.comp h₁)
    have hK : MeasurePreserving (fun p : (Film × Θ) × Film =>
        (R p.1,roll (-D (R p.1)) p.2)) ((ρ.prod ν).prod ρ)
          ((Measure.pi fun _ : Fin (n+1) => ρ).prod ρ) :=
      hR.skew_product mR (Filter.Eventually.of_forall fun p => (roll_mp hc _).map_eq)
    have hC := (measurePreserving_piFinSuccAbove (fun _ : Fin (n+2) => ρ) 0).symm _
    have hG := hC.comp (Measure.measurePreserving_swap.comp (hK.comp hE))
    refine ⟨Film × Θ,inferInstance,ρ.prod ν,inferInstance,_,hG,?_⟩
    have hf : MeasurePreserving Prod.fst (ρ.prod (ρ.prod ν)) ρ := measurePreserving_fst
    have hl := (measurePreserving_fst (μ := ρ.prod ν) (ν := ρ)).comp hE
    have hk := (measurePreserving_snd (μ := ρ.prod ν) (ν := ρ)).comp hE
    have hr := measurePreserving_snd.comp (hK.comp hE)
    filter_upwards [hf.quasiMeasurePreserving.ae hreg,
      ((late_mp hc t).comp hf).quasiMeasurePreserving.ae hreg,
      hk.quasiMeasurePreserving.ae hreg,hl.quasiMeasurePreserving.ae hs,
      hr.quasiMeasurePreserving.ae (h (σ 0))] with ω a₁ a₂ a₃ a₄ a₅
    let k := attachFilm t ω.1 (late t ω.2.1)
    let g₀ := roll (-D (R (E ω).1)) k
    have e₁ : roll (D (R (E ω).1)) g₀ = k := by
      change roll _ (roll _ k) = k
      rw [roll_sum]
      apply Subtype.ext
      apply Prod.ext <;> funext i <;> simp [roll,Graphical.shift,Graphical.shiftMarks]
    have e₂ : attachFilm t (roll (D (R (E ω).1)) g₀) (late t ω.1) = ω.1 := by
      rw [e₁,← attach_early t k,early_attach,attach_early,attach_late]
    have a₂ : regular (frames (late t ω.1)) := a₂
    have a₄ : Stacked w t (n+1) (late t ω.1) 0 (D (R (E ω).1))
        (∑ i, c (σ i.succ) (R (E ω).1 i)) := a₄
    have a₅ : Stacked w t 1 g₀ 0 (d (σ 0) g₀) (c (σ 0) g₀) := a₅
    have := stack_one ht (by rw [e₂]; exact a₁) a₂ (by rw [e₁]; exact a₃) a₄ a₅
    rw [e₂] at this
    rw [Fin.sum_univ_succ,Fin.sum_univ_succ (fun i => c (σ i) _),add_comm (d (σ 0) _),
      add_comm (c (σ 0) _)]
    exact this

end TetrominoDeposition.Shells.Costs
