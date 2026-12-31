/-
Le Chen. L:mix-a71: the cost bounds L:mix-cost for the film of one
diagram, in every slab of physical time. The bounds are known in the slab of the ages [0, T].
The dictionary of the shells reads them on the film in [-T, 0], and the law of the clocks
moves them to any start. Book, Chapter 19.
-/
module

public import TetrominoDeposition.Mix.Strip.Fit
public import TetrominoDeposition.Mix.Strip.Single
public import TetrominoDeposition.Mix.CostTarget
public import TetrominoDeposition.Mix.RadiiTarget
import TetrominoDeposition.Mix.Shell.Negative
import TetrominoDeposition.Mix.Interior.Setting
import TetrominoDeposition.Mix.Interior.Bridge
import TetrominoDeposition.Mix.Interior.Pieces
import TetrominoDeposition.Mix.FreeScores.Reduce
import TetrominoDeposition.Shells.HistoryJoin.Slide
import TetrominoDeposition.Shells.CuttingPlanarity.Cutting
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open MeasureTheory Set Filter

namespace TetrominoDeposition.Mix.Strip

open Ages (Diagram)
open Cell (AxisZ)
open Graphical (Counts Marks)
open Shells
open Shells.Dual (phi)
open Shells.HistoryJoin (slide_layer)
open Shells.PanelShift (slide)

universe v

variable {κ : Const} {S : Type v} [MeasurableSpace S] {X : Diagram S}

/-- The units belong to the diagram X, with the scale A₀ and the dual cost cut at the speed qs. -/
structure Fitting (U : Units κ) (X : Diagram S) (A₀ : ℝ → ℝ) (t₀ qs lam : ℝ) : Prop where
  steady : U.Steady
  α_eq : U.α = X.α
  d_eq : U.d = X.d
  v_eq : U.v = rawSpeed X
  t₀_le : t₀ ≤ κ.t₀
  scale : ∀ s, U.A s = A₀ (max s κ.t₀)
  mono : ∀ s t, t₀ ≤ s → s ≤ t → A₀ s ≤ A₀ t
  cone : 2*U.q ≤ qs
  cut : ∀ h x, 0 < h → h*cutDual X qs lam (x/h) = U.Φ h (-x)
  inside : ∀ h x, 0 < h → |x| ≤ qs*h → h*phi X.speed (x/h) = U.Φ h (-x)

/-- The bounds for the ages [0, T] of one record are the tests of the film in [-T, 0]. -/
theorem film_fits {U : Units κ} {A₀ : ℝ → ℝ} {t₀ qs lam C T y u : ℝ} {ν : ℕ}
    (F : Fitting U X A₀ t₀ qs lam) (hC : 0 ≤ C) (hT : κ.t₀ ≤ U.α*T) (hu : 1 ≤ u) {ω : S × S}
    (hreg : RegularAxis (film X ω)) (h0 : ∀ z, ¬ Launch (film X ω) 0 z)
    (hg : Graphical.good (X.N ω.2))
    (hω : ω.2 ∈ costsHold X A₀ t₀ qs lam (1/8) C ν 0 (U.α*T) u y) :
    U.Fits (1/8) C ν T y u (-T) (film X ω) := by
  intro c e i j ht
  have hα := U.α_pos
  have hd := U.d_pos
  have hT₀ := (U.pos_of_ge hT).le
  have hc := tested_mem hT₀ (-T) c.2
  have he := tested_mem hT₀ (-T) e.2
  have lc := slide_layer (r := -T) c.2.layer
  have le := slide_layer (r := -T) e.2.layer
  have ht' : time (slide (-T) c.1) < time (slide (-T) e.1) := by
    rw [time_slide,time_slide]; linarith
  unfold Units.Fit
  generalize slide (-T) c.1 = c at *
  generalize slide (-T) e.1 = e at *
  rw [neg_add_cancel] at hc he
  let r := U.α*(-time e)
  let f := U.α*(-time c)
  have hr : 0 ≤ r := mul_nonneg hα.le (by linarith [he.2])
  have hrf : r < f := mul_lt_mul_of_pos_left (by linarith) hα
  have hfT : f ≤ 0+U.α*T := by
    rw [zero_add]
    exact mul_le_mul_of_nonneg_left (by linarith [hc.1]) hα.le
  have er : -(X.physical r : ℝ) = time e := by
    rw [Interior.physical_real X hr,← F.α_eq,mul_div_cancel_left₀ _ hα.ne',neg_neg]
  have ef : -(X.physical f : ℝ) = time c := by
    rw [Interior.physical_real X (hr.trans hrf.le),← F.α_eq,mul_div_cancel_left₀ _ hα.ne',neg_neg]
  have hlt : X.physical r < X.physical f := Interior.physical_lt X hr hrf
  obtain ⟨w,w1,w2,hw⟩ := Shell.negative_side (Y := film X ω) (n := X.N ω.2) (b := X.B ω.2)
    (a := c) (c := e) hreg (CuttingPlanarity.cutting _) hg rfl hlt (fun _ => h0)
    (by rw [ef]; exact lc.imp_right fun h => h.resolve_right fun h => h.1 rfl)
    (by rw [er]; exact le.imp_right fun h => h.resolve_right fun h => h.1 rfl)
  let h := U.α*(time e-time c)
  have hh : 0 < h := mul_pos hα (by linarith)
  have efr : f-r = h := by simp only [f,r,h]; ring
  have base := hω r f i j hr hrf hfT
  dsimp only at base
  rw [efr] at base
  obtain ⟨lo,up⟩ := base
  -- the budget and the error in the two notations
  have eT : U.A (U.α*T) = A₀ (max (U.α*T) t₀) := by
    rw [F.scale,max_eq_left hT,max_eq_left (F.t₀_le.trans hT)]
  have eV : costBudget A₀ t₀ (U.α*T) u y h i j = U.allowance T y u h i j := by
    unfold costBudget Units.allowance
    rw [← eT]
    rfl
  rw [eV] at lo up
  have hV := pow_pos (zero_lt_one.trans_le
    (allowance_one (U := U) (y := y) hT₀ hu h i j)) ν
  have hA : A₀ (max h t₀) ≤ U.A h := by
    rw [F.scale]
    exact F.mono _ _ (le_max_right _ _) (max_le_max_left h F.t₀_le)
  have hE : C*A₀ (max h t₀)*U.allowance T y u h i j^ν ≤ C*U.A h*U.allowance T y u h i j^ν :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hA hC) hV.le
  have hx : -((i:ℝ)-j) = (j:ℝ)-i := neg_sub _ _
  have price {p : History} (hp : p.Across (film X ω) none c e) :
      U.d*p.cost U.v = pathCost X h p.reward := by
    have e1 := Interior.cost_scaled (X := X) (t := h) p.reward
    have e2 : h/X.α = time e-time c := by
      rw [← F.α_eq]
      exact mul_div_cancel_left₀ _ hα.ne'
    rw [e2] at e1
    rw [← e1,F.d_eq,F.v_eq,History.cost,History.duration,hp.2.1,hp.2.2]
    rfl
  have eD (E : ℝ) : U.d*(C*E/U.d*U.allowance T y u h i j^ν) =
      C*E*U.allowance T y u h i j^ν := by
    field_simp
  constructor
  · intro p hp
    obtain ⟨V,hV'⟩ := (hw i j p.reward).1 ⟨p,hp,rfl⟩
    have k := lo w ⟨w1,w2⟩ p.reward V hV'
    rw [efr,F.cut h _ hh,hx,← price hp.1] at k
    refine le_of_mul_le_mul_left ?_ hd
    refine le_trans (le_of_eq ?_) ((sub_le_sub_left hE _).trans k)
    change U.d*((1-1/8)*(U.Φ h ((j:ℝ)-i)/U.d)-C*U.A h/U.d*U.allowance T y u h i j^ν) = _
    rw [mul_sub,eD]
    field_simp
  · intro h1 h2
    have h1' : |(i:ℝ)-j| ≤ qs*h := by
      rw [abs_sub_comm]
      refine h1.trans ?_
      change (1+1)*(U.α*U.q)*(time e-time c) ≤ _
      calc (1+1)*(U.α*U.q)*(time e-time c) = 2*U.q*h := by simp only [h]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right F.cone hh.le
    have h2' : C*U.allowance T y u h i j^ν ≤ h := (div_le_iff₀' hα).1 h2
    obtain ⟨q,V,hs,hK⟩ := up h1' h2' w w1 w2
    obtain ⟨p,hp,rfl⟩ := (hw i j q).2 ⟨V,hs⟩
    have k : U.d*p.cost U.v ≤ _ := (price hp.1).trans_le (efr ▸ hK)
    rw [F.inside h _ hh h1',hx] at k
    refine ⟨p,hp.1,hp.2.1,hp.2.2,le_of_mul_le_mul_left ?_ hd⟩
    refine (k.trans (add_le_add_right hE _)).trans (le_of_eq ?_)
    change _ = U.d*((1+1/8)*(U.Φ h ((j:ℝ)-i)/U.d)+C*U.A h/U.d*U.allowance T y u h i j^ν)
    rw [mul_add,eD]
    field_simp

/-- The cost bounds of X give those of its film, in all slabs. -/
theorem film_costs {U : Units κ} {A₀ : ℝ → ℝ} {t₀ qs lam C : ℝ} {ν : ℕ}
    (F : Fitting U X A₀ t₀ qs lam) (hC : 0 ≤ C)
    (hev : ∀ T u z : ℝ, 1 ≤ T → 1 ≤ u → ∃ G : Set (Counts × Marks), MeasurableSet G ∧
      let record := fun ω =>
        Cell.modSlab (X.N ω) (Cell.marks (X.B ω)) (X.physical 0) (X.physical (0+T))
      (∀ᵐ ω ∂X.law, record ω ∈ G → ω ∈ costsHold X A₀ t₀ qs lam (1/8) C ν 0 T u z) ∧
        X.law.real {ω | record ω ∉ G} ≤ C*Real.exp (-u)) :
    CostsOn U (X.law.prod X.law) (film X) (C+1) ν := by
  intro T hT a y u hu
  have := X.prob
  have hT₀ := (U.pos_of_ge hT).le
  obtain ⟨A,hA⟩ := fits_visible (U := U) (ε := 1/8) (C := C) (T := T) (y := y) (u := u) (k := ν) a
  refine ⟨A,hA.1,?_,?_,fun Y hY _ hm => fits_compare F.steady hT₀ hu hY ((hA.2 Y hY).1 hm)⟩
  · intro Y Z hY hZ hs
    refine propext ((hA.2 Y hY).trans (Iff.trans ?_ (hA.2 Z hZ).symm))
    exact ⟨fits_agree hT₀ fun t ht z => hs t ht z trivial,
      fits_agree hT₀ fun t ht z => (hs t ht z trivial).symm⟩
  obtain ⟨D⟩ := Interior.film_data X
  have e1 : (X.law.prod X.law).real {ω | film X ω ∉ A} = (X.law.prod X.law).real
      {ω | ¬ U.Fits (1/8) C ν T y u a (film X ω)} := by
    refine measureReal_congr ?_
    filter_upwards [FreeScores.film_regular X] with ω hω using not_congr (hA.2 _ hω.1)
  have hr : ∃ E, Reads (fun Y => ¬ U.Fits (1/8) C ν T y u (-T) Y) E := by
    obtain ⟨E,hE⟩ := fits_visible (U := U) (ε := 1/8) (C := C) (T := T) (y := y) (u := u)
      (k := ν) (-T)
    exact ⟨Eᶜ,hE.1.compl,fun Y hY => not_congr (hE.2 Y hY)⟩
  rw [e1,Interior.event_shift D (fun b Y => ¬ U.Fits (1/8) C ν T y u b Y)
    (fun _ _ _ _ h => not_congr (fits_iff hT₀ h)) a hr]
  obtain ⟨G,-,hG,hp⟩ := hev (U.α*T) u y (κ.t₀_ge.trans hT) hu
  dsimp only at hG hp
  set Z : Set S := {ω | Cell.modSlab (X.N ω) (Cell.marks (X.B ω)) (X.physical 0)
    (X.physical (0+U.α*T)) ∉ G}
  have hsnd : (X.law.prod X.law).real (univ ×ˢ Z) = X.law.real Z := by
    rw [measureReal_def,Measure.prod_prod,measure_univ,one_mul,measureReal_def]
  have hb : C*Real.exp (-u) ≤ (C+1)*Real.exp (-u) :=
    mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
  refine le_trans ?_ (hsnd.le.trans (hp.trans hb))
  have hg : ∀ᵐ ω ∂X.law.prod X.law, Graphical.good (X.N ω.2) :=
    (Measure.quasiMeasurePreserving_snd (μ := X.law)).ae
      ((Cell.search_event X.clocks.1).mono fun _ h => h.1)
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [hg,FreeScores.film_regular X,Shells.Interior.quiet_line X.clocks 0,
    (Measure.quasiMeasurePreserving_snd (μ := X.law)).ae hG] with ω hg hω h0 hG hn
  refine ⟨mem_univ _,fun hm => hn ?_⟩
  exact film_fits F hC hT hu hω.1 h0 hg (hG hm)

end TetrominoDeposition.Mix.Strip
