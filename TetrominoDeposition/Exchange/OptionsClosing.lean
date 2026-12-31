/-
Le Chen. The closure M10, first half: the pieces joined for one separation. Book, Chapter
16.
-/
module

public import TetrominoDeposition.Exchange.OptionsClosingTarget
import TetrominoDeposition.Exchange.OptionsChain
import TetrominoDeposition.Exchange.OptionsDecent
import TetrominoDeposition.Exchange.OptionsModelCount
import TetrominoDeposition.Exchange.OptionsFail
import TetrominoDeposition.Exchange.OptionsCuts

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal

namespace TetrominoDeposition.Exchange

open Cell (AxisZ)
open Cell.Chord (Film frames flags)
open Shells
open Shells.Count
open Shells.Variables

namespace Closing

lemma power_exp {n : ℕ} (hn : 1 ≤ n) (a : ℝ) : (n:ℝ)^a = Real.exp (Real.log n * a) :=
  Real.rpow_def_of_pos (by exact_mod_cast hn) a

lemma radius_exp (j : ℕ) : radius j = Real.exp (j * Real.log 2) := by
  rw [Real.exp_natCast_mul,Real.exp_log two_pos]
  rfl

/-- The radii of the index interval lie between n^δ and n^e. -/
lemma radius_between {n : ℕ} (hn : 1 ≤ n) {δ e : ℝ} (he : 0 ≤ e) {j : ℕ}
    (hj : j ∈ indices δ e n) : (n:ℝ)^δ ≤ radius j ∧ radius j ≤ (n:ℝ)^e := by
  have h2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hl : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn)
  obtain ⟨h₁,h₃⟩ := Finset.mem_Ico.mp hj
  rw [power_exp hn,power_exp hn,radius_exp]
  constructor
  · refine Real.exp_le_exp.mpr ?_
    have := (Nat.le_ceil _).trans (Nat.cast_le (α := ℝ).mpr h₁)
    rw [div_le_iff₀ h2] at this
    linarith
  · refine Real.exp_le_exp.mpr ?_
    have := (Nat.cast_le (α := ℝ).mpr (Nat.lt_succ_iff.mp h₃)).trans
      (Nat.floor_le (div_nonneg (mul_nonneg he hl) h2.le))
    rw [le_div_iff₀ h2] at this
    linarith

/-- The rounded cuts: integer times with room for the largest radius, and the sites of `bulk`. -/
def grid (n : ℕ) (e H : ℝ) : Finset (ℝ × ℤ) :=
  open scoped Classical in
  (((Finset.Icc (0:ℤ) ((n:ℤ)^2)).filter fun t : ℤ =>
    60*(n:ℝ)^e ≤ (t:ℝ) ∧ (t:ℝ)+60*(n:ℝ)^e ≤ H) ×ˢ
    Finset.Icc (-(n:ℤ)^4) ((n:ℤ)^4)).image fun q => ((q.1:ℝ),q.2)

lemma grid_card {n : ℕ} (hn : 6 ≤ n) (e H : ℝ) : ((grid n e H).card : ℝ) ≤ (n:ℝ)^(7:ℝ) := by
  classical
  have h₁ : (grid n e H).card ≤ (n^2+1)*(2*n^4+1) := by
    refine Finset.card_image_le.trans ?_
    rw [Finset.card_product]
    refine Nat.mul_le_mul ((Finset.card_filter_le _ _).trans ?_) ?_ <;> rw [Int.card_Icc]
    · have : (n:ℤ)^2 = ((n^2 : ℕ) : ℤ) := by push_cast; rfl
      omega
    · have : (n:ℤ)^4 = ((n^4 : ℕ) : ℤ) := by push_cast; rfl
      omega
  have h₂ : (n^2+1)*(2*n^4+1) ≤ n^7 := by
    have k₁ : 1 ≤ n^2 := Nat.one_le_pow _ _ (by omega)
    have k₂ : 1 ≤ n^4 := Nat.one_le_pow _ _ (by omega)
    calc _ ≤ (2*n^2)*(3*n^4) := Nat.mul_le_mul (by omega) (by omega)
      _ = 6*n^6 := by ring
      _ ≤ n*n^6 := Nat.mul_le_mul_right _ hn
      _ = n^7 := by ring
  have h₃ : (n:ℝ)^(7:ℝ) = ((n^7 : ℕ) : ℝ) := by
    push_cast
    exact_mod_cast Real.rpow_natCast (n:ℝ) 7
  rw [h₃]
  exact_mod_cast h₁.trans h₂

lemma grid_mem {n : ℕ} {e H t : ℝ} {x : ℤ} (h : (t,x) ∈ grid n e H) :
    60*(n:ℝ)^e ≤ t ∧ t+60*(n:ℝ)^e ≤ H := by
  classical
  obtain ⟨q,hq,he⟩ := Finset.mem_image.mp h
  rw [← (Prod.mk.inj he).1]
  exact (Finset.mem_filter.mp (Finset.mem_product.mp hq).1).2

/-- The rounded cut of a cut in the bulk. -/
lemma grid_floor {n : ℕ} {e H t₁ : ℝ} {x : ℤ} (hH : H ≤ (n:ℝ)^(2:ℝ))
    (h₁ : 60*(n:ℝ)^e+1 ≤ t₁) (h₂ : t₁+60*(n:ℝ)^e+1 ≤ H) (hx : |(x:ℝ)| ≤ (n:ℝ)^(4:ℝ)) :
    ((⌊t₁⌋:ℝ),x) ∈ grid n e H := by
  classical
  have hp : 0 ≤ (n:ℝ)^e := by positivity
  have k₁ := Int.floor_le t₁
  have k₂ := Int.lt_floor_add_one t₁
  rw [show (n:ℝ)^(2:ℝ) = (n:ℝ)^2 by exact_mod_cast Real.rpow_natCast (n:ℝ) 2] at hH
  rw [show (n:ℝ)^(4:ℝ) = (n:ℝ)^4 by exact_mod_cast Real.rpow_natCast (n:ℝ) 4,abs_le] at hx
  refine Finset.mem_image.mpr ⟨(⌊t₁⌋,x),Finset.mem_product.mpr ⟨Finset.mem_filter.mpr
    ⟨Finset.mem_Icc.mpr ⟨Int.floor_nonneg.mpr (by linarith),?_⟩,by linarith,by linarith⟩,
    Finset.mem_Icc.mpr ⟨?_,?_⟩⟩,rfl⟩
  · have : (⌊t₁⌋:ℝ) ≤ (n:ℝ)^2 := by linarith
    exact_mod_cast this
  · exact_mod_cast hx.1
  · exact_mod_cast hx.2

/-- The largest site and the horizon are below n^(e+5). -/
lemma range_le {n : ℕ} (hn : 2 ≤ n) {e : ℝ} (he : 0 ≤ e) :
    (n:ℝ)^(2:ℝ) + (n:ℝ)^(4:ℝ) ≤ (n:ℝ)^(e+5) := by
  have h2 : (2:ℝ) ≤ n := by exact_mod_cast hn
  have h1 : (1:ℝ) ≤ n := by linarith
  calc _ ≤ (n:ℝ)^(4:ℝ) + (n:ℝ)^(4:ℝ) :=
        add_le_add (Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)) le_rfl
    _ = 2 * (n:ℝ)^(4:ℝ) := by ring
    _ ≤ (n:ℝ) * (n:ℝ)^(4:ℝ) := mul_le_mul_of_nonneg_right h2 (by positivity)
    _ = (n:ℝ)^(5:ℝ) := by
        rw [show (5:ℝ) = 1+4 by norm_num,Real.rpow_add (by linarith),Real.rpow_one]
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le h1 (by linarith)

/-- The count has room at the grid point nearest to a cut with room 60 r. -/
lemma room {S : Scales} {H r t : ℝ} (x : ℤ) (hr : 0 < r) (h₁ : 60*r ≤ t) (h₂ : t+60*r ≤ H) :
    Count.Room H (6*r) (countCentre S r (nearest S r t x)) := by
  have h := abs_le.mp (nearest_time S hr t x)
  refine ⟨by positivity,?_,?_⟩ <;> simp only [countCentre]
  · linarith [h.1]
  · linarith [h.2]

/-- The two parts of the bound have one power. -/
lemma two_powers {n : ℕ} (hn : 1 ≤ n) {κ K K' : ℝ} (hK : 0 ≤ K) (hK' : 0 ≤ K') {a : ℝ≥0∞}
    (ha : a ≤ ENNReal.ofReal (K * (n:ℝ)^(-κ))) :
    2 * (a + ENNReal.ofReal (K' * (n:ℝ)^(-(1:ℝ)))) ≤
      ENNReal.ofReal ((2*(K+K'+1)) * (n:ℝ)^(-(min κ 1))) := by
  have h1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have p₁ : (n:ℝ)^(-κ) ≤ (n:ℝ)^(-(min κ 1)) :=
    Real.rpow_le_rpow_of_exponent_le h1 (neg_le_neg (min_le_left _ _))
  have p₂ : (n:ℝ)^(-(1:ℝ)) ≤ (n:ℝ)^(-(min κ 1)) :=
    Real.rpow_le_rpow_of_exponent_le h1 (neg_le_neg (min_le_right _ _))
  have p₀ : 0 ≤ (n:ℝ)^(-(min κ 1)) := by positivity
  calc _ ≤ 2 * (ENNReal.ofReal (K * (n:ℝ)^(-κ)) + ENNReal.ofReal (K' * (n:ℝ)^(-(1:ℝ)))) := by
        gcongr
    _ = ENNReal.ofReal (2 * (K * (n:ℝ)^(-κ) + K' * (n:ℝ)^(-(1:ℝ)))) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity),ENNReal.ofReal_mul two_pos.le,
          ENNReal.ofReal_ofNat]
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        nlinarith [mul_le_mul_of_nonneg_left p₁ hK,mul_le_mul_of_nonneg_left p₂ hK']

end Closing

open Closing

theorem closingSupply.{u} : ClosingSupply.{u} := by
  classical
  intro α Ω _ P _ N B hN g Q S v hS hcon hins hest δ e D₀ ε w hδ hδe hD₀ hε hw
  have := Cell.stored_prob hN
  have he : 0 < e := hδ.trans hδe
  -- S1 on films
  obtain ⟨ρ,hρp,hρ,-⟩ := Cell.Chord.build_model hN
  have hlaw : P.map (Cell.stored N B) = ρ.map half := half_law hN hρ
  obtain ⟨ρ₀,hρ₀,hc⟩ := hcon ρ hρ δ e (e+5) hδ hδe (by linarith)
  obtain ⟨U,Gₛ,c₁,c₂,-,c₄,c₅,c₆⟩ := hc ρ₀ hρ₀ le_rfl
  change LocalTests S.B (((ρ.map half).prod (ρ.map half)).prod
    ((ρ.map half).prod (ρ.map half))) U at c₁
  change Exponential (((ρ.map half).prod (ρ.map half)).prod
    ((ρ.map half).prod (ρ.map half))) U at c₂
  change Frequency (((ρ.map half).prod (ρ.map half)).prod
    ((ρ.map half).prod (ρ.map half))) U ρ₀ δ e at c₄
  rw [← hlaw] at c₁ c₂ c₄
  -- the constants
  obtain ⟨Z₀,K',hZ₀,hK',hround⟩ := roundedSupply α Ω P N B ρ hN hρ S.B U Gₛ ρ₀ δ e hρ₀ hδ hδe
    c₁ c₂ c₄ c₅ (1/10) (ε/2) 7 (by norm_num) (by norm_num) (by positivity) (by norm_num)
  obtain ⟨D,C₁,hD,hC₁,hchain⟩ := chainSupply α ρ hρ S v (v 0) ρ₀ δ e (e+5) U Gₛ hS hδ hδe c₆
    Z₀ D₀ hZ₀ hD₀
  obtain ⟨G,hG,hcount⟩ := modelCountSupply α Ω P N B hN S v hS (failSupply _ S v hS hins) hest
    C₁ D δ e hC₁ hD hδ hδe
  obtain ⟨ξ,hξ,hξ1,hcount⟩ := hcount (ε/2) (w/20) (by positivity) (by positivity)
  obtain ⟨d,hd,hchain⟩ := hchain ξ w hξ hξ1 hw
  obtain ⟨κ,K,hκ,hK,hcount⟩ := hcount d hd
  refine ⟨ξ,hξ,hξ1,min κ 1,2*(K+K'+1),lt_min hκ one_pos,by positivity,?_⟩
  filter_upwards [hround,hchain,hcount,ModelCount.radii_eventually (e := e) hδ hG,
    eventually_ge_atTop 6] with n hround hchain hcount hG hn H h l hH0 hH hh hhB hl hj hreach hfilm
  have hn1 : 1 ≤ n := by omega
  have hbt {j : ℕ} (hj : j ∈ indices δ e n) := radius_between hn1 he.le hj
  have hrange := range_le (by omega : 2 ≤ n) he.le
  have hp4 : 0 ≤ (n:ℝ)^(4:ℝ) := by positivity
  -- one event for all rounded cuts
  let centres : ℕ → Finset (ℤ × ℤ) := fun j =>
    (grid n e H).image fun i => nearest S (radius j) i.1 i.2
  have hroom : ∀ j ∈ indices δ e n, ∀ a ∈ centres j,
      Count.Room H (6*radius j) (countCentre S (radius j) a) := by
    intro j hj a ha
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ha
    have k := grid_mem hi
    exact room i.2 (ModelCount.radius_pos j) (by linarith [(hbt hj).2]) (by linarith [(hbt hj).2])
  obtain ⟨I,T,hm,hIT,hsmall⟩ := hcount H l centres hreach hroom
  set T₀ := {X | ∃ R ⊆ indices δ e n, ε/2 * ((indices δ e n).card : ℝ) < (R.card : ℝ) ∧
    Chain (Q.prod Q) (cylinders S D) d centres I T R X}
  obtain ⟨E,mE,hE,hgood⟩ := hround Z₀ le_rfl 1 le_rfl (grid n e H)
    (fun i j => (cylinders S D).lo j (nearest S (radius j) i.1 i.2))
    (fun i j => (cylinders S D).hi j (nearest S (radius j) i.1 i.2))
    (fun i j => (cylinders S D).sites j (nearest S (radius j) i.1 i.2))
    T₀ (Decent ρ S D H l G) H
    (decentSupply α ρ hρ S v D H l G hS hD (hfilm ρ hρ)) hH0 (grid_card hn e H) (fun i j => by
      have := ModelCount.radius_pos j
      change gridTime (radius j) _ - 6*radius j ≤ gridTime (radius j) _ + 6*radius j
      linarith)
  refine ⟨E,mE,hE.trans (two_powers hn1 hK hK' hsmall),fun ω hω t₁ x h₁ h₂ hx => ?_⟩
  have hi := grid_floor hH h₁ h₂ hx
  have hc := grid_mem hi
  obtain ⟨Y,y₁,y₂,y₃,y₄,y₅⟩ := hgood ω hω _ hi
  refine ⟨Y,y₁,y₂,fun p hp => ?_⟩
  by_contra hbad
  rw [not_le] at hbad
  set J := indices δ e n
  set A := J.filter fun j => FailsAt l H (radius j) (S.W (radius j)) (S.B (radius j)) D₀ ξ w t₁ x Y
  set V := J.filter fun j => ¬ (Sound U (Gₛ 1) ρ₀ Z₀ 1 j (⌊t₁⌋:ℝ) x Y ∧
    (ρ.prod ρ) {y | ¬ Sound U (Gₛ 1) ρ₀ Z₀ 1 j (⌊t₁⌋:ℝ) x
      (renew S D j (nearest S (radius j) (⌊t₁⌋:ℝ) x) Y (axis y))} ≤ ENNReal.ofReal (1/10))
  have hV : (V.card : ℝ) ≤ ε/2 * (J.card : ℝ) := y₅
  have hsplit : (A.card : ℝ) ≤ ((A \ V).card : ℝ) + (V.card : ℝ) := by
    have := Finset.card_le_card_sdiff_add_card (s := A) (t := V)
    exact_mod_cast this
  have hsub : A \ V ⊆ J := Finset.sdiff_subset.trans (Finset.filter_subset _ _)
  refine y₄ ⟨A \ V,hsub,by linarith,?_⟩
  change Chain ((P.map (Cell.stored N B)).prod (P.map (Cell.stored N B))) _ _ _ _ _ _ _
  rw [hlaw]
  have hsite (z : ℤ) (hz : |(z:ℝ)| ≤ (n:ℝ)^(2:ℝ)) : |(z:ℝ)-x| ≤ (n:ℝ)^(e+5) := by
    linarith [abs_sub (z:ℝ) x]
  refine hchain 1 H h (⌊t₁⌋:ℝ) t₁ x l G centres I T Y p le_rfl ?_ hh (fun j hj' => ⟨?_,
    ⟨by linarith,fun k => hsite _ (hl k),hsite _ hj,?_,?_⟩,Finset.mem_image_of_mem _ hi,?_⟩)
    hm hIT y₃ hp _ hsub fun j hj' => ?_
  · rw [abs_le]
    constructor <;> linarith [Int.floor_le t₁,Int.lt_floor_add_one t₁]
  · exact hhB.trans (hS.mono (mem_Ioi.mpr (by positivity)) (ModelCount.radius_pos j) (hbt hj').1)
  · linarith [(hbt hj').2]
  · linarith [(hbt hj').2]
  · have := hG j hj'
    change Tests ((P.map (Cell.stored N B)).prod (P.map (Cell.stored N B))) _ _ _ _ at this
    rwa [hlaw] at this
  · obtain ⟨k₁,k₂⟩ := Finset.mem_sdiff.mp hj'
    obtain ⟨k₃,k₄⟩ := Finset.mem_filter.mp k₁
    have k₅ := not_not.mp fun k => k₂ (Finset.mem_filter.mpr ⟨k₃,k⟩)
    exact ⟨k₅.1,k₅.2,k₄⟩

end TetrominoDeposition.Exchange
