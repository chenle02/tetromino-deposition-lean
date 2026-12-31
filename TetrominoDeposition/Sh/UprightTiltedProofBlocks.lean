/-
Le Chen. T:sh-order, I10d. P:sh-bar-count III.2. Book, Chapter 20. Take the finite union
of grid cost tests over all blocks. Adapted from Shells.Tilted.Blocks.
-/
module

public import TetrominoDeposition.Sh.UprightTiltedProofUpper
public import TetrominoDeposition.Sh.UprightTiltedProofCoarse
public import TetrominoDeposition.Sh.UprightTiltedProofDecrease
public import TetrominoDeposition.Shells.Tilted.Blocks

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Sh.Upright.TiltedPanel

open Graphical (Counts Time good regular ring Clocks)
open Shells Shells.Variables
open Cell (AxisZ)
open Shells.Tilted

open Diameter TetrominoDeposition.Shells.Dual

universe u

variable {S : Scales} {v : ℝ → ℝ}

/-- Both cost bounds with the error C b(t) Y over one duration t. -/
def BlockGood (S : Scales) (v : ℝ → ℝ) (c C q₁ L Y : ℝ) (X : AxisZ) (a t : ℝ) : Prop :=
  CostBelow v c q₁ L X a t (C*S.B t*Y) ∧ CostAbove v C q₁ L X a t (C*S.B t*Y)

lemma BlockGood.mono {c C q₁ L L' Y : ℝ} {X : AxisZ} {a t : ℝ} (hL : L ≤ L')
    (h : BlockGood S v c C q₁ L' Y X a t) : BlockGood S v c C q₁ L Y X a t :=
  ⟨fun s hs hx hd => h.1 s hs (hx.trans hL) hd,fun x y hx hd => h.2 x y (hx.trans hL) hd⟩

theorem block_tail (paths : UprightPaths.{u})
    (hv : Upright.Speed.{u} v) (hS : S.Physical v)
    (hF : Upright.FixedTails.{u} (v 0) S.B) (hd : Upright.TwoBins.{u} (v 0) S) :
    ∃ q₁ c₀ C c ν T : ℝ, 0 < q₁ ∧ 0 < c₀ ∧ 0 < C ∧ 0 < c ∧ 0 < ν ∧ ν ≤ 1 ∧ S.t₀ ≤ T ∧
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (N : Ω → Counts) (M : Ω → Cell.Bits), MarkedClocks 1 P N M →
        ∀ a t L Y : ℝ, 1 ≤ L → 1 ≤ Y → T*Y ≤ t →
          (P.prod P).real {w | ¬ BlockGood S v c₀ C q₁ (L*S.W t) Y
            (Prod.map (Cell.stored N M) (Cell.stored N M) w) a t} ≤
              C*L*Real.exp (-(c*Y^ν)) := by
  have hst : Standing S v := ⟨hS,hv.1,hv.2.1⟩
  obtain ⟨B,b,t₀,hB,hb,_,hI⟩ := hF
  obtain ⟨q₂,c₂,C₂,T₂,hq₂,hc₂,hC₂,hT₂,-,hlow⟩ := coarse.{u} hst (half_pos hb)
    (levelBound_pos hB (half_pos hb)) (le_max_left S.t₀ t₀) (D := 1) zero_le_one
  obtain ⟨C₁,c₁,ν₁,r₁,hC₁,hc₁,hν₁,hjoin⟩ := long_join.{u} paths hS hd
    (D := 3) (by norm_num)
  obtain ⟨q₃,C₃,c₃,T₃,hq₃,hC₃,hc₃,hT₃,hupp⟩ := upper.{u} hst hC₁ hc₁ hν₁ (r₁ := r₁)
  obtain ⟨q₄,-,hq₄,-,hn,-⟩ := three_parts hst
  let C := 5*C₂+C₃
  have hC : 0 < C := by positivity
  refine ⟨min q₂ (min q₃ q₄),c₂,C,min c₃ 1,min ν₁ 1,max T₂ T₃,lt_min hq₂ (lt_min hq₃ hq₄),hc₂,hC,
    lt_min hc₃ one_pos,lt_min hν₁ one_pos,min_le_right _ _,hT₂.trans (le_max_left _ _),?_⟩
  intro Ω _ P _ N M hm a t L Y hL hY ht
  have hY₀ : 0 < Y := by linarith
  have hT₀ : 0 < T₂ := hS.t₀_pos.trans_le hT₂
  have ht₂ : T₂ ≤ t := by
    have h₁ : T₂*1 ≤ max T₂ T₃*Y := mul_le_mul (le_max_left _ _) hY zero_le_one
      (hT₀.le.trans (le_max_left _ _))
    linarith
  have ht₃ : T₃*Y ≤ t := (mul_le_mul_of_nonneg_right (le_max_right _ _) hY₀.le).trans ht
  have ht₀ : 0 < t := hT₀.trans_le ht₂
  have hW := hS.W_pos ht₀
  have hBt := hS.pos t ht₀
  set f := Prod.map (Cell.stored N M) (Cell.stored N M)
  have hs := Cell.stored_meas hm
  have hlow' := hlow (hs.prodMap hs) (clockLawSupply axisShift 1 Ω P N M hm)
    (by filter_upwards [lineInput.{u}.2.2 1 zero_lt_one Ω P N M hm] with w hw
        exact (lineInput.{u}.2.1 _ hw.1).1)
    (uniform_bins paths hS hB hb hm (fun _ _ _ _ _ hn _ ht _ hz => (hI _ _ _ hn _ ht _ hz).1)) t a
  have hupp' := hupp (hjoin Ω P N M hm) t a 0 L Y hL hY ht₃
  let G := ⌈L⌉₊
  have hG : L ≤ G := Nat.le_ceil L
  have hG' : (G:ℝ) ≤ L+1 := (Nat.ceil_lt_add_one (by linarith)).le
  let E : ℤ → Set (Ω × Ω) := fun k => {w | ¬ ∀ q : History, Diameter.panel a t (f w) q →
    |(q.start:ℝ)-k*S.W t| ≤ 1*S.W t → |(q.displacement:ℝ)| ≤ q₂*t →
      c₂*(t*phi v (|(q.displacement:ℝ)|/t))-C₂*S.B t*Y ≤ Upright.cost (v 0) q}
  set F := {w | ¬ ∀ (c d : Layer) (x y : ℤ), IsLayer none c → IsLayer none d →
    time c = a → time d = a+t → |(x:ℝ)-0| ≤ L*S.W t → |(y:ℝ)-x| ≤ q₃*t →
      Slab.Reach (f w) (v 0) c d x y (C₃*(t*phi v (|(y:ℝ)-x|/t))+C₃*S.B t*Y)}
  have hsub : {w | ¬ BlockGood S v c₂ C (min q₂ (min q₃ q₄)) (L*S.W t) Y (f w) a t} ⊆
      (⋃ k ∈ Finset.Icc (-(G:ℤ)) G, E k) ∪ F := by
    intro w hbad
    by_contra hgood
    obtain ⟨hg₁,hg₂⟩ := not_or.mp hgood
    have hg₂ := not_not.mp hg₂
    have hBY : 0 ≤ S.B t*Y := by positivity
    refine hbad ⟨fun q hq hx hd => ?_,fun x y hx hd => ?_⟩
    · let k := ⌊(q.start:ℝ)/S.W t⌋
      obtain ⟨h₁,h₂⟩ := abs_le.mp hx
      have h₃ : (q.start:ℝ)/S.W t ≤ L := (div_le_iff₀ hW).mpr h₂
      have h₄ : -L ≤ (q.start:ℝ)/S.W t := (le_div_iff₀ hW).mpr (by linarith)
      have h₅ : k ∈ Finset.Icc (-(G:ℤ)) G := by
        rw [Finset.mem_Icc]
        refine ⟨Int.le_floor.mpr ?_,?_⟩
        · push_cast; linarith
        · have : (k:ℝ) ≤ G := (Int.floor_le _).trans (h₃.trans hG)
          exact_mod_cast this
      have h₆ : w ∉ E k := fun h => hg₁ (mem_biUnion h₅ h)
      have h₇ := not_not.mp h₆ q hq (by
        have e₁ : (k:ℝ)*S.W t ≤ q.start := (le_div_iff₀ hW).mp (Int.floor_le _)
        have e₂ : (q.start:ℝ) < (k+1)*S.W t := (div_lt_iff₀ hW).mp (Int.lt_floor_add_one _)
        rw [abs_le]
        constructor <;> linarith) (hd.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) ht₀.le))
      change c₂*(t*phi v (|(q.displacement:ℝ)|/t))-C*S.B t*Y ≤ _
      have h₈ : C₂*(S.B t*Y) ≤ C*(S.B t*Y) :=
        mul_le_mul_of_nonneg_right (by change C₂ ≤ 5*C₂+C₃; linarith) hBY
      linarith
    · have hd' := hd.trans (mul_le_mul_of_nonneg_right
        ((min_le_right q₂ _).trans (min_le_left q₃ q₄)) ht₀.le)
      have hd₄ := hd.trans (mul_le_mul_of_nonneg_right
        ((min_le_right q₂ _).trans (min_le_right q₃ q₄)) ht₀.le)
      obtain ⟨p,p₁,p₂,p₃,p₄⟩ := hg₂ (before a) (before (a+t)) x y (.inl rfl) (.inl rfl) rfl rfl
        (by rwa [sub_zero]) hd'
      refine ⟨p,p₁,p₂,p₃,p₄.trans ?_⟩
      have h₁ := hn t _ ht₀.le hd₄
      have h₂ : C₃ ≤ C := by change C₃ ≤ 5*C₂+C₃; linarith
      have h₃ := mul_le_mul_of_nonneg_right h₂ h₁
      have h₄ := mul_le_mul_of_nonneg_right h₂ hBY
      change C₃*part v t ((y:ℝ)-x)+C₃*S.B t*Y ≤ _
      linarith
  have hE : ∀ k ∈ Finset.Icc (-(G:ℤ)) G, (P.prod P).real (E k) ≤ C₂*Real.exp (-Y) := fun k _ =>
    hlow' (k*S.W t) Y ht₂ hY
  have hcard : ((Finset.Icc (-(G:ℤ)) G).card:ℝ) ≤ 5*L := by
    have h₁ : (Finset.Icc (-(G:ℤ)) G).card = 2*G+1 := by
      rw [Int.card_Icc]
      omega
    rw [h₁]
    push_cast
    linarith
  have hYν : Y^(min ν₁ 1) ≤ Y^ν₁ := Real.rpow_le_rpow_of_exponent_le hY (min_le_left _ _)
  have hY₁ : Y^(min ν₁ 1) ≤ Y := by
    simpa using Real.rpow_le_rpow_of_exponent_le hY (min_le_right ν₁ 1)
  have hYp : 0 < Y^(min ν₁ 1) := Real.rpow_pos_of_pos hY₀ _
  set Z := Real.exp (-(min c₃ 1*Y^(min ν₁ 1)))
  have hZ : 0 < Z := Real.exp_pos _
  have e₁ : Real.exp (-Y) ≤ Z := Real.exp_le_exp.mpr (neg_le_neg
    ((mul_le_of_le_one_left hYp.le (min_le_right _ _)).trans hY₁))
  have e₂ : Real.exp (-(c₃*Y^ν₁)) ≤ Z := Real.exp_le_exp.mpr (neg_le_neg
    (mul_le_mul (min_le_left _ _) hYν hYp.le hc₃.le))
  have h₁ : (P.prod P).real (⋃ k ∈ Finset.Icc (-(G:ℤ)) G, E k) ≤ 5*L*(C₂*Z) := by
    refine (measureReal_biUnion_finset_le _ _).trans ((Finset.sum_le_card_nsmul _ _ _ hE).trans ?_)
    rw [nsmul_eq_mul]
    exact mul_le_mul hcard (mul_le_mul_of_nonneg_left e₁ hC₂.le) (by positivity) (by positivity)
  have h₂ : (P.prod P).real F ≤ C₃*L*Z :=
    hupp'.trans (mul_le_mul_of_nonneg_left e₂ (by positivity))
  refine (measureReal_mono hsub (measure_ne_top _ _)).trans
    ((measureReal_union_le _ _).trans ((add_le_add h₁ h₂).trans (le_of_eq ?_)))
  change 5*L*(C₂*Z)+C₃*L*Z = (5*C₂+C₃)*L*Z
  ring

/-- Every block of the m intervals of duration r. -/
def AllBlocks (S : Scales) (v : ℝ → ℝ) (c C q₁ L Y : ℝ) (X : AxisZ) (a r : ℝ) (m : ℕ) : Prop :=
  ∀ i n : ℕ, 0 < n → i+n ≤ m → BlockGood S v c C q₁ L Y X (a+i*r) (n*r)

theorem blocks_tail (paths : UprightPaths.{u})
    (hv : Upright.Speed.{u} v) (hS : S.Physical v)
    (hF : Upright.FixedTails.{u} (v 0) S.B) (hd : Upright.TwoBins.{u} (v 0) S) :
    ∃ q₁ c₀ C c ν T : ℝ, 0 < q₁ ∧ 0 < c₀ ∧ 0 < C ∧ 0 < c ∧ 0 < ν ∧ ν ≤ 1 ∧ S.t₀ ≤ T ∧
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (N : Ω → Counts) (M : Ω → Cell.Bits), MarkedClocks 1 P N M →
        ∀ (m : ℕ) (a r L Y : ℝ), 1 ≤ m → 1 ≤ L → 1 ≤ Y → T*Y ≤ r →
          (P.prod P).real {w | ¬ AllBlocks S v c₀ C q₁ (L*S.W r) Y
            (Prod.map (Cell.stored N M) (Cell.stored N M) w) a r m} ≤
              2*C*(m:ℝ)^2*L*Real.exp (-(c*Y^ν)) := by
  obtain ⟨q₁,c₀,C,c,ν,T,hq₁,hc₀,hC,hc,hν,hν₁,hT,h⟩ := block_tail.{u} paths hv hS hF hd
  refine ⟨q₁,c₀,C,c,ν,T,hq₁,hc₀,hC,hc,hν,hν₁,hT,?_⟩
  intro Ω _ P _ N M hm m a r L Y hm₁ hL hY hr
  have hT₀ : 0 < T := hS.t₀_pos.trans_le hT
  have hr₀ : 0 < r := (mul_pos hT₀ (by linarith)).trans_le hr
  set f := Prod.map (Cell.stored N M) (Cell.stored N M)
  let J := Finset.range m ×ˢ Finset.Icc 1 m
  let E : ℕ × ℕ → Set (Ω × Ω) := fun j =>
    {w | ¬ BlockGood S v c₀ C q₁ (L*S.W (j.2*r)) Y (f w) (a+j.1*r) (j.2*r)}
  have hn : ∀ n : ℕ, 1 ≤ n → r ≤ n*r := fun n hn =>
    le_mul_of_one_le_left hr₀.le (by exact_mod_cast hn)
  have hsub : {w | ¬ AllBlocks S v c₀ C q₁ (L*S.W r) Y (f w) a r m} ⊆ ⋃ j ∈ J, E j := by
    intro w hbad
    by_contra hgood
    refine hbad fun i n hn₀ hin => ?_
    have hj : (i,n) ∈ J := by simp only [J,Finset.mem_product,Finset.mem_range,Finset.mem_Icc]; omega
    have h₁ : w ∉ E (i,n) := fun h => hgood (mem_biUnion hj h)
    exact (not_not.mp h₁).mono
      (mul_le_mul_of_nonneg_left (hS.W_mono hr₀ (hn n hn₀)) (by linarith))
  have hE : ∀ j ∈ J, (P.prod P).real (E j) ≤ C*L*Real.exp (-(c*Y^ν)) := fun j hj => by
    simp only [J,Finset.mem_product,Finset.mem_range,Finset.mem_Icc] at hj
    exact h Ω P N M hm _ _ L Y hL hY (hr.trans (hn j.2 hj.2.1))
  refine (measureReal_mono hsub (measure_ne_top _ _)).trans
    ((measureReal_biUnion_finset_le _ _).trans ((Finset.sum_le_card_nsmul _ _ _ hE).trans ?_))
  have hcard : (J.card:ℝ) = (m:ℝ)^2 := by simp [J,sq]
  rw [nsmul_eq_mul,hcard]
  have h₂ : 0 ≤ C*(m:ℝ)^2*L*Real.exp (-(c*Y^ν)) := by positivity
  linarith

end TetrominoDeposition.Sh.Upright.TiltedPanel
