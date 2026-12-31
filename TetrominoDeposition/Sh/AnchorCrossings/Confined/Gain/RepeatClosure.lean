/- Le Chen. D1–D3, IV.1. Apply the power estimate with a fixed multiplier and a growing
duration. Adapted from Shells.Repeat.Closure. -/
module

public import TetrominoDeposition.Sh.AnchorCrossings.Confined.Gain.RepeatLimit
public import TetrominoDeposition.Sh.AnchorCrossings.Confined.Gain.RepeatGood
public import TetrominoDeposition.Shells.Repeat.Closure

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Function
open scoped Classical ENNReal NNReal

namespace TetrominoDeposition.Sh.Crossing.Confined.Gain

open Graphical (Counts Clocks)
open Shells Shells.Diameter
open Cell (AxisZ Tag)
open Refill (cost)
open Variables (Scales Shape)

namespace Repetition

open Topology
open Repeat (Price Quiet logs rational_quiet window_finite toll toll_zero toll_lip toll_nonneg toll_near)

section scale

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Graphical.Counts} {B : Ω → Cell.Bits} {α : unitInterval}
  {S : Scales} {w : ℝ → ℝ} {F : Shape} {A B' J : Set ℤ}
  {B₀ C u v ε q β A₀ ρ δ e h a s z ε₀ Mc : ℝ} {k k' : ℕ}

/-- The assertion at one scale s, with h the height, δ the least length of a
piece and e the error on pieces of length of order h. -/
lemma at_scale (hcl : MarkedClocks α P N B) (hS : S.Physical w) (valid : F.Valid S w B₀)
    (hP : Price F.Φ F.C q β) (hv : 0 ≤ v) (hC : 1 ≤ C) (hu : 1 ≤ u) (hk1 : (1:ℝ) ≤ k)
    (hε0 : 0 < ε) (hε4 : ε < 1/4) (hεk : ε*k = 1/1000)
    (hq : 0 < q) (hqF : q < F.q/2) (hβ : 0 < β) (hA₀ : 1 ≤ A₀) (hβA : 6 < 4*β*A₀)
    (hspeed : q + 5/(β*A₀) < F.q) (hρ : 0 < ρ) (hMc : Mc = 1 + q + (v+ρ)/(3*β))
    (hs8 : 8 ≤ s) (hh0 : 0 < h) (hδ : 0 < δ) (he : 0 ≤ e)
    (n1 : C*logs S u Mc s^k' ≤ δ)
    (n2 : C*S.errB (2*A₀*k*h+1)*logs S u Mc s^k' + (F.C+v) ≤ e)
    (n3 : C*S.errB s*logs S u Mc s^k' ≤ ρ*s) (n4 : 2*A₀*k*h+2 ≤ s)
    (m1 : (2*F.C+β+v)*20 ≤ h) (m2 : e ≤ h/100) (m4 : 1 ≤ (F.q-q)*δ)
    (m5 : (β*q+v)*δ ≤ h/4) (m6 : δ ≤ h/4) (m7 : 6*k*h/β ≤ s/4)
    (hAn : A.Nonempty) (hAJ : A ⊆ J) (hJw : J ⊆ siteWindow z (s/4))
    (cost : (P.prod P).real {ω | ¬ SlabCost.Comparison S v F ε C k' a s (⌊z⌋:ℤ) u
      (Prod.map (Cell.stored N B) (Cell.stored N B) ω)} ≤ ε₀) :
    (P.prod P).real {ω | ¬ Connects v a s (v*(2*A₀*k*h)+(4*k+1)*h) A B' univ
        (Prod.map (Cell.stored N B) (Cell.stored N B) ω)} ≤
      (P.prod P).real {ω | ¬ Connects v a s h A B' J
        (Prod.map (Cell.stored N B) (Cell.stored N B) ω)}^k + ε₀ := by
  have hs0 : 0 < s := by linarith
  have hFC : 0 ≤ F.C := zero_le_one.trans valid.C_ge
  have hkh : h ≤ k*h := le_mul_of_one_le_left hh0.le hk1
  have hkh0 : 0 < k*h := hh0.trans_le hkh
  have hA0kh : k*h ≤ A₀*(k*h) := le_mul_of_one_le_left hkh0.le hA₀
  have eL : 2*A₀*k*h = 2*(A₀*(k*h)) := by ring
  have hδL : δ ≤ 2*A₀*k*h := by rw [eL]; linarith
  have hz : |z - (⌊z⌋:ℤ)| ≤ 1 := by
    rw [abs_of_nonneg (sub_nonneg.2 (Int.floor_le z))]; linarith [Int.lt_floor_add_one z]
  have win : ∀ i : ℤ, |(i:ℝ)-z| ≤ s/4 → |(i:ℝ)-(⌊z⌋:ℤ)| ≤ s/4+1 := fun i hi => by
    have := abs_sub_le (i:ℝ) z (⌊z⌋:ℤ)
    linarith
  let V : Finset ℤ := (window_finite (⌊z⌋:ℤ) (Mc*s)).toFinset
  have hV : (V : Set ℤ) = siteWindow (⌊z⌋:ℤ) (Mc*s) := Set.Finite.coe_toFinset _
  have hr0 : 0 ≤ (v+ρ)/(3*β) := by positivity
  have hMc0 : 0 ≤ Mc := by rw [hMc]; positivity
  have hsM : s ≤ Mc*s := le_mul_of_one_le_left hs0.le (by linarith)
  have hJV : J ⊆ (V : Set ℤ) := fun i hi => by
    rw [hV]; exact (win i (hJw hi)).trans (by linarith)
  have hAf : A.Finite := (window_finite z (s/4)).subset (hAJ.trans hJw)
  have hms := Cell.stored_meas hcl
  have hH : (4*k+1)*h ≤ 5*(k*h) := by linarith
  have hreg : ∀ᵐ ω ∂P.prod P,
      RegularAxis (Prod.map (Cell.stored N B) (Cell.stored N B) ω) ∧
      Quiet a (a+s) (Prod.map (Cell.stored N B) (Cell.stored N B) ω) ∧
      ∀ n, Interior.GridExact a (a+s) n V (Prod.map (Cell.stored N B) (Cell.stored N B) ω) := by
    have hex := Interior.grid_exact hcl (by linarith : a < a+s)
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (Selected.good_half_ae hcl),
      Measure.quasiMeasurePreserving_snd.ae (Selected.good_half_ae hcl), hex,
      rational_quiet hcl] with ω hx hy he hr
    obtain ⟨n, b, hn, e1⟩ := hx
    obtain ⟨m, c, hm, e2⟩ := hy
    exact ⟨⟨n, m, b, c, hn, hm, Prod.ext e1 e2⟩, ⟨fun n => (he n).1, hr⟩, fun n => (he n).2 V⟩
  have hlaw : ∀ n, ((P.prod P).map (Prod.map (Cell.stored N B) (Cell.stored N B))).map
      (Interior.grid a (a+s) n V) = Measure.pi fun i =>
        ((P.prod P).map (Prod.map (Cell.stored N B) (Cell.stored N B))).map
          fun X => Interior.grid a (a+s) n V X i := fun n => by
    have := Interior.grid_law hcl (by linarith : a < a+s) n V
    dsimp only at this
    rwa [Measure.map_prod_map P P hms hms] at this
  have hloc : ∀ ω ∈ {ω | SlabCost.Comparison S v F ε C k' a s (⌊z⌋:ℤ) u
        (Prod.map (Cell.stored N B) (Cell.stored N B) ω)},
      RegularAxis (Prod.map (Cell.stored N B) (Cell.stored N B) ω) →
      Local (Prod.map (Cell.stored N B) (Cell.stored N B) ω) F.Φ v a s (2*A₀*k*h) δ ε e F.q
        (siteWindow (⌊z⌋:ℤ) s) (V : Set ℤ) := by
    intro ω hω hX
    rw [hV]
    refine local_of_cost (Λ := logs S u Mc s) (w := w) hX valid hS hω hP hv hβ hε0.le hε4.le
      (by linarith) hu hδ hδL n4 le_rfl (mul_nonneg hMc0 hs0.le) hsM le_rfl
      ?_ ?_ n1 (by linarith)
    · have : 0 ≤ (v+ρ)/(3*β)*s := mul_nonneg hr0 hs0.le
      rw [hMc]; linarith
    · have e : 3*β*(Mc*s-s) = 3*β*q*s + (v+ρ)*s := by rw [hMc]; field_simp; ring
      have : 0 ≤ 3*β*q*s := by positivity
      rw [e]; linarith
  have hI : ∀ x, toll β A x ≤ (4*k+1)*h+h/2 → x ∈ siteWindow (⌊z⌋:ℤ) s := by
    intro x hx
    obtain ⟨x', hx', hd'⟩ := toll_near (β := β) hAn hAf x
    have h1 : |(x':ℝ)-x| ≤ 6*k*h/β := by
      rw [le_div_iff₀ hβ]; linarith
    have h2 := win x' (hJw (hAJ hx'))
    change |(x:ℝ)-(⌊z⌋:ℤ)| ≤ s
    have h3 := abs_sub_le (x:ℝ) x' (⌊z⌋:ℤ)
    rw [abs_sub_comm (x:ℝ) x'] at h3
    linarith
  have hlong : (4*k+1)*h + e < 3*β*(2*A₀*k*h) := by
    have h1 : 6*(k*h) < 4*β*A₀*(k*h) := mul_lt_mul_of_pos_right hβA hkh0
    have h2 : 3*β*(2*A₀*k*h) = 3/2*(4*β*A₀*(k*h)) := by ring
    linarith
  have hcone' : q*(2*A₀*k*h) + (4*k+1)*h/β ≤ F.q*(2*A₀*k*h) := by
    have h1 : (4*k+1)*h/β ≤ 5*(k*h)/β := div_le_div_of_nonneg_right hH hβ.le
    have h3 : 5/(β*A₀) ≤ F.q - q := by linarith
    have h4 := mul_le_mul_of_nonneg_right h3 (by positivity : 0 ≤ A₀*(k*h))
    have h5 : 5/(β*A₀)*(A₀*(k*h)) = 5*(k*h)/β := by field_simp
    have h6 : 0 ≤ 5*(k*h)/β := by positivity
    rw [h5] at h4
    rw [eL]; linarith
  have g₁ : 2*ε*(2*((4*k+1)*h+e)) + 2*F.C + 4*e ≤ h/2 := by
    have h1 : ε*(k*h) = h/1000 := by rw [← mul_assoc, hεk]; ring
    have h2 : ε*e ≤ e := mul_le_of_le_one_left he (by linarith)
    have h3 : ε*((4*k+1)*h) ≤ ε*(5*(k*h)) := mul_le_mul_of_nonneg_left hH hε0.le
    have h4 : 2*ε*(2*((4*k+1)*h+e)) = 4*(ε*((4*k+1)*h)) + 4*(ε*e) := by ring
    rw [h4]; linarith
  exact power_limit (hms.prodMap hms) hs0 hreg hlaw cost hloc hP hv hFC hq.le hβ he hε0.le hε4.le
    hδ hδL (by linarith) (toll_lip hβ.le) (toll_nonneg hβ.le) (fun x hx => toll_zero hx) hI
    (fun x _ => toll_near hAn hAf x) hJV hAJ hlong (by linarith) hcone' (by linarith) g₁
    (by linarith) hh0.le (by linarith) (by linarith) (by linarith)

end scale

end Repetition

end TetrominoDeposition.Sh.Crossing.Confined.Gain
