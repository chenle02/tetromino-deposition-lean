/-
Le Chen. T:sh-order. One sequence of old-field tests for each slab and site
(Chapter 20).
-/
module

public import TetrominoDeposition.Sh.Contacts.Available
public import TetrominoDeposition.Cell.LocalTests

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set
open scoped ENNReal

namespace TetrominoDeposition.Sh.Contacts

open Graphical

open AnchorTest (connected segmentFailure)
open Cell (ClockField fieldOf)
open Cell.SpatialTest (IsLocal box)
universe u
variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω}
  {N : Ω → Counts} {s l : Time} {i : ℤ} {h w v b r om K c C : ℝ}

def Ready (P : Measure Ω) (N : Ω → Counts) (x : Ω) (s l : Time) (i : ℤ)
    (w v b r C : ℝ) : Prop :=
  Available P N x s l i w v b r ∧
  connected (N x) v s l i (w+1) (b/10^5/(1+v)) C ∧
  ¬ segmentFailure (N x) v (s+l) l i (b/10^5)

def price (K c h om Y y : ℝ) : ℝ :=
  K * (1+Y)^K * Real.exp (-(c*h^(1/4:ℝ)*y^(1-om/4)))

def SiteTests (P : Measure Ω) (N : Ω → Counts) (s l : Time) (i : ℤ)
    (h w v b r C om K c : ℝ) : Prop :=
  ∃ F : ℕ → Set ClockField,
    (∀ j : ℕ, let Y := (2:ℝ)^j * l
      IsLocal (box (s+l) (K*Y).toNNReal i (K*Y)) (F j) ∧
      P {x | fieldOf (N x) full ∈ F j} ≤ ENNReal.ofReal (price K c h om Y (2^j))) ∧
    ∀ᵐ x ∂P, (∀ j, fieldOf (N x) full ∉ F j) → Ready P N x s l i w v b r C

lemma box_widen {d : Time} {R X : ℝ} {U : Set ClockField}
    (hu : IsLocal (box s d i R) U) (hd : (d:ℝ) ≤ X) (hr : R ≤ X) :
    IsLocal (box s X.toNNReal i X) U := by
  have he : d ≤ X.toNNReal := by
    change (d:ℝ) ≤ (X.toNNReal:ℝ)
    exact hd.trans (Real.le_coe_toNNReal _)
  exact hu.mono fun _ _ hz =>
    ⟨hz.1.trans hr, lt_of_le_of_lt (tsub_le_tsub_left he _) hz.2.1, hz.2.2⟩

lemma price_mono {D B z Y y : ℝ} (hB : 0 ≤ B) (hBK : B ≤ K) (hD : D ≤ K)
    (hY : 0 ≤ Y) (hz : c*h^(1/4:ℝ)*y^(1-om/4) ≤ z) :
    B * (1+Y)^D * Real.exp (-z) ≤ price K c h om Y y := by
  unfold price
  have : 1 ≤ 1+Y := by linarith
  have hK := hB.trans hBK
  gcongr

lemma joint_site {B D z e f : ℝ} (hK : 1 ≤ K) (hC : 1 ≤ C) (hB : 1 ≤ B)
    (hl : 1 ≤ (l:ℝ)) (hw : w ≤ (l:ℝ)) (hCB : 1+C+B ≤ K)
    (hD : D ≤ K) (hbig : 293 ≤ K)
    (he : c*h^(1/4:ℝ) ≤ e) (hf : c*h^(1/4:ℝ) ≤ f) (hz : c*h^(1/4:ℝ) ≤ z)
    {U V : Set ClockField} {F : ℕ → Set ClockField}
    (hu : IsLocal (box (s+l) l i (w + 4 * (73 * (l:ℝ)))) U)
    (hv : IsLocal (box (s+l) l i (C*l)) V)
    (ha : ∀ j : ℕ, IsLocal (box (s+l) (B * ((2:ℝ)^j*l)).toNNReal i (B * ((2:ℝ)^j*l))) (F j))
    (pu : P {x | fieldOf (N x) full ∈ U} ≤ ENNReal.ofReal (Real.exp (-e)))
    (pv : P {x | fieldOf (N x) full ∈ V} ≤ ENNReal.ofReal (C * Real.exp (-f)))
    (pa : ∀ j : ℕ, P {x | fieldOf (N x) full ∈ F j} ≤ ENNReal.ofReal
      (B * (1+(2:ℝ)^j*l)^D * Real.exp (-(z * ((2:ℝ)^j)^(1-om/4)))))
    (hready : ∀ᵐ x ∂P, fieldOf (N x) full ∉ U → fieldOf (N x) full ∉ V →
      (∀ j, fieldOf (N x) full ∉ F j) → Ready P N x s l i w v b r C) :
    SiteTests P N s l i h w v b r C om K c := by
  refine ⟨fun j => if j = 0 then (U ∪ V) ∪ F 0 else F j, ?_, ?_⟩
  · intro j
    dsimp only
    have hj : B * ((2:ℝ)^j*l) ≤ K * ((2:ℝ)^j*l) := by gcongr; linarith
    have loc := box_widen (ha j) (X := K * ((2:ℝ)^j*l))
      (by rw [Real.coe_toNNReal _ (by positivity)]; exact hj) hj
    split
    · subst j
      simp only [pow_zero,one_mul] at *
      have hd := le_mul_of_one_le_left (NNReal.coe_nonneg l) hK
      refine ⟨((box_widen hu hd (by nlinarith)).union (box_widen hv hd
        (mul_le_mul_of_nonneg_right (by linarith) (NNReal.coe_nonneg l)))).union loc, ?_⟩
      let H (A : Set ClockField) := {x | fieldOf (N x) full ∈ A}
      change P ((H U ∪ H V) ∪ H (F 0)) ≤ _
      apply (measure_union_le _ _).trans
      apply (add_le_add (le_trans (measure_union_le _ _) (add_le_add pu pv)) (pa 0)).trans
      simp only [pow_zero,one_mul,Real.one_rpow,mul_one]
      rw [← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      unfold price
      rw [Real.one_rpow,mul_one]
      have hw' : 1 ≤ (1+(l:ℝ))^K := Real.one_le_rpow (by linarith) (by linarith)
      have hb' : (1+(l:ℝ))^D ≤ (1+(l:ℝ))^K :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) hD
      calc
        _ ≤ (1+C+B) * (1+(l:ℝ))^K * Real.exp (-(c*h^(1/4:ℝ))) := by
          rw [add_mul,add_mul,add_mul,one_mul,add_mul]
          refine add_le_add (add_le_add ?_ ?_) ?_
          · exact (Real.exp_le_exp.mpr (neg_le_neg he)).trans
              (le_mul_of_one_le_left (by positivity) hw')
          · gcongr
            exact le_mul_of_one_le_right (by positivity) hw'
          · gcongr
        _ ≤ _ := by gcongr
    · exact ⟨loc,(pa j).trans (ENNReal.ofReal_le_ofReal
        (price_mono (by linarith) (by linarith) hD (by positivity)
          (mul_le_mul_of_nonneg_right hz (by positivity))))⟩
  · filter_upwards [hready] with x hx
    intro hF
    have hu' := hF 0
    simp only [ite_true, mem_union, not_or] at hu'
    exact hx hu'.1.1 hu'.1.2 fun j => by
      by_cases hj : j = 0
      · subst j; exact hu'.2
      · simpa only [hj, ↓reduceIte] using hF j

end TetrominoDeposition.Sh.Contacts
