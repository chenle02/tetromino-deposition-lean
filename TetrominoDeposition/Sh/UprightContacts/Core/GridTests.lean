/-
Le Chen. I5. Book, Chapter 20. Adapted from SQ1 Q7, Sh/Contacts/ GridTests, GridList,
Screen.
-/
module

public import TetrominoDeposition.Sh.UprightContacts.Core.GridPolynomial
public import TetrominoDeposition.Sh.UprightContacts.Core.GreedyLocal
public import TetrominoDeposition.Sh.UprightContacts.Core.WindowSpace
public import TetrominoDeposition.Cell.SlabTwoLists

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

section
open MeasureTheory Set
open scoped ENNReal

namespace TetrominoDeposition.Sh.Upright.IntegerContacts

open Graphical
open Cell (ClockField fieldOf)
open Cell.BoxRedraw (strip)
open Cell.SpatialTest (IsLocal)
open BarTest (band)
open GridTests (bag bag_local bag_bound mem_bag)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {N : Ω → Counts} {p om K c h w v b r C : ℝ} {L m : ℕ} {s₀ ℓ : Time} {i : ℤ}

/-- The same grid handles the small dyadic tests and the remaining tail.
The exceptional null set is common to all slab numbers and integer centres. -/
lemma grid_tests (ho : 0 < om) (ho' : om < 1/4) (hp : 16/om < p)
    (hc : 0 < c) (hK : 1 ≤ K) (hL : K+300 ≤ (L:ℝ))
    (hx : GridRates.cutoff p (700*K) L c ≤ h) (hl : h ≤ ℓ) (hu : (ℓ:ℝ) ≤ h^3)
    (hm : h^p ≤ m) (hm' : (m:ℝ) ≤ 2*h^p) (hs : (m:Time)*ℓ ≤ s₀)
    (ht : ∀ q < m, ∀ e : ℤ, SiteTests P N (blockEnd s₀ ℓ (q+1)) ℓ e h w v b r C om K c) :
    let R := h+(m:ℝ)*ℓ
    ∃ E : ℕ → ℕ → Set ClockField,
      (∀ q < m, ∀ j : ℕ,
        IsLocal (strip (band i ((L:ℝ)*max R ((2:ℝ)^j*ℓ)))
          (blockEnd s₀ ℓ (q + L*2^j)) (blockEnd s₀ ℓ q)) (E q j) ∧
        (2^j ≤ m → P {x | fieldOf (N x) full ∈ E q j} ≤
          ENNReal.ofReal (Real.exp (-((m:ℝ)*ℓ)^(1-om) * (((L*2^j:ℕ):ℝ)/m)) / ((m:ℝ)+1))) ∧
        (m ≤ 2^j → P {x | fieldOf (N x) full ∈ E q j} ≤
          ENNReal.ofReal (Real.exp (-(((2:ℝ)^j*ℓ)^(1-om)))))) ∧
      ∀ᵐ x ∂P, ∀ q < m, (∀ j, fieldOf (N x) full ∉ E q j) →
        ∀ e : ℤ, |(e:ℝ)-i| ≤ 300*R → Ready P N x (blockEnd s₀ ℓ (q+1)) ℓ e w v b r C := by
  intro R
  have hh := (GridRates.cutoff_one _ _ _ _).trans hx
  have hp₀ : 0 ≤ p := (show 0 ≤ 16/om by positivity).trans hp.le
  have hm₁ := (Real.one_le_rpow hh hp₀).trans hm
  have hR : 1 ≤ R := hh.trans (le_add_of_nonneg_right (by positivity))
  have hlR : (ℓ:ℝ) ≤ R := (le_mul_of_one_le_left (NNReal.coe_nonneg ℓ) hm₁).trans
    (le_add_of_nonneg_left (zero_le_one.trans hh))
  have hL₁ : 1 ≤ (L:ℝ) := by linarith only [hK,hL]
  have hK₁ : 1 ≤ 700*K := by linarith only [hK]
  unfold SiteTests at ht
  choose! F hb hr using ht
  refine ⟨fun q j => bag i R (fun e => F q e j), ?_, ?_⟩
  · intro q hq j
    refine ⟨bag_local hK hL hs hq (fun e => (hb q hq e j).1), ?_⟩
    have hy : 1 ≤ (2:ℝ)^j := one_le_pow₀ (by norm_num)
    have hprob := bag_bound (F := fun e => F q e j) i hK hR (NNReal.coe_nonneg ℓ)
      hlR hy (fun e => (hb q hq e j).2)
    obtain ⟨small,large⟩ := GridRates.at_cutoff hL₁ ho ho' hp hc hK₁ hx hl hu hm hm' hy
    constructor
    · intro hj
      refine hprob.trans (ENNReal.ofReal_le_ofReal ?_)
      rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, neg_mul]
      exact small (by exact_mod_cast hj)
    · intro hj
      exact hprob.trans (ENNReal.ofReal_le_ofReal (large (by exact_mod_cast hj)))
  · have all := ae_all_iff.mpr fun q : Fin m =>
      ae_all_iff.mpr fun e : ℤ => hr q.val q.isLt e
    filter_upwards [all] with x hx' q hq hn e he
    exact hx' ⟨q,hq⟩ e fun j hf => hn j (mem_bag he hf)

end TetrominoDeposition.Sh.Upright.IntegerContacts

end

section
open MeasureTheory Set

namespace TetrominoDeposition.Sh.Upright.IntegerContacts

open Graphical
open Cell (ClockField fieldOf)
open Cell.Redraw (TestList failed)

universe u

/-- Choose the skip length and the test constants before the space, the slab
count and the deterministic cut. The good slab can depend on the record. -/
lemma grid_list {p om K c : ℝ} (ho : 0 < om) (ho' : om < 1/4)
    (hp : 16/om < p) (hc : 0 < c) (hK : 1 ≤ K) :
    ∃ K' c' H : ℝ, 1 ≤ K' ∧ 0 < c' ∧ 1 ≤ H ∧
      ∀ {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {N : Ω → Counts} {h w v b r C : ℝ} {m : ℕ} {s₀ s ℓ : Time} {i : ℤ},
        MarkedClocks 1 P N (fun _ => full) → 1 ≤ h → H ≤ h → h ≤ ℓ → (ℓ:ℝ) ≤ h^3 →
        h^p ≤ m → (m:ℝ) ≤ 2*h^p →
        (∀ q < m, ∀ e : ℤ, SiteTests P N (blockEnd s₀ ℓ (q+1)) ℓ e h w v b r C om K c) →
        (m:Time)*ℓ ≤ s₀ → s₀ ≤ s →
        ∃ (lev : ℕ → ℕ) (u : ℕ → Time) (z : ℕ → ℤ) (F : ℕ → Set ClockField),
          TestList P N (fun _ => full) s i om 1 K' c' h lev u z (fun _ => univ) F ∧
          ∀ᵐ x ∂P, fieldOf (N x) full ∉ failed s (fun _ => univ) F →
            ∃ q < m, ∀ e : ℤ, |(e:ℝ)-i| ≤ 300*(h + (m:ℝ)*ℓ) →
              Ready P N x (blockEnd s₀ ℓ (q+1)) ℓ e w v b r C := by
  let L := ⌈K+300⌉₊
  have hL : K+300 ≤ (L:ℝ) := Nat.le_ceil _
  have hL₁ : 1 ≤ L := by
    exact_mod_cast (show 1 ≤ (L:ℝ) by linarith only [hL,hK])
  obtain ⟨K',c',hK',hc',hg⟩ := greedy_list.{u} hL₁ ho (by linarith only [ho'])
  refine ⟨K',c',GridRates.cutoff p (700*K) L c,hK',hc',GridRates.cutoff_one _ _ _ _,?_⟩
  intro Ω _ P _ N h w v b r C m s₀ s ℓ i hcl hh hx hl hu hm hm' ht hs hs'
  have hp₀ : 0 ≤ p := (show 0 ≤ 16/om by positivity).trans hp.le
  have hm₁ : 1 ≤ m := by exact_mod_cast (Real.one_le_rpow hh hp₀).trans hm
  obtain ⟨E,hE,hready⟩ := grid_tests (i := i) ho ho' hp hc hK hL hx hl hu hm hm' hs ht
  obtain ⟨lev,u,z,F,hT,hF⟩ := hg (i := i) (E := E) hcl hm₁ hh hl hs'
    (fun q hq j => (hE q hq j).1) (fun q hq j => (hE q hq j).2.1)
    (fun q hq j => (hE q hq j).2.2)
  refine ⟨lev,u,z,F,hT,?_⟩
  filter_upwards [hready] with x hgood hsafe
  obtain ⟨q,hq,havoid⟩ := hF _ hsafe
  exact ⟨q,hq,hgood q hq havoid⟩

end TetrominoDeposition.Sh.Upright.IntegerContacts

end

section
open MeasureTheory Set
open scoped ENNReal

namespace TetrominoDeposition.Sh.Upright.IntegerContacts

open Graphical

open Cell (ClockField fieldOf)
open Cell.Redraw (TestList failed)
universe u

def Screen {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) (N : Ω → Counts)
    (m : ℕ) (s R ℓ : Time) (i : ℤ) (h w v b r C om d K c : ℝ) : Prop :=
  ∃ (l : ℕ → ℕ) (u : ℕ → Time) (z : ℕ → ℤ) (F : ℕ → Set ClockField),
    TestList P N (fun _ => full) s i om d K c h l u z (fun _ => univ) F ∧
    ∀ᵐ x ∂P, fieldOf (N x) full ∉ failed s (fun _ => univ) F →
      (∃ τ ∈ Ioc (s - h.toNNReal) s, ring (N x) (i+1) τ) ∧
      RegularWindow (N x) s R i (400*R) h ∧
      ∃ q : ℕ, q < m ∧ ∀ e : ℤ, |(e:ℝ)-i| ≤ 300*R →
        Ready P N x (blockEnd (s - h.toNNReal) ℓ (q+1)) ℓ e w v b r C

lemma screen_supply (hp : PathMaxima) (hs : ScoreMaxima) (hsp : BarSpatial.{u})
    {om p K c : ℝ} (ho : 0 < om) (ho' : om < 1/4) (hp' : 16/om < p)
    (hK : 1 ≤ K) (hc : 0 < c) :
    ∃ d K₀ c₀ H : ℝ, 0 < d ∧ 1 ≤ K₀ ∧ 0 < c₀ ∧ 1 ≤ H ∧
      ∀ {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {N : Ω → Counts} {h w v b r C : ℝ} {m : ℕ} {s R ℓ : Time},
        MarkedClocks 1 P N (fun _ => full) → 296 ≤ h → H ≤ h → h ≤ ℓ → (ℓ:ℝ) ≤ h^3 →
        h^p ≤ m → (m:ℝ) ≤ 2*h^p →
        R = h.toNNReal + (m:Time)*ℓ → R ≤ s →
        (∀ a : Time, ∀ e : ℤ, SiteTests P N a ℓ e h w v b r C om K c) →
        ∀ i : ℤ, Screen P N m s R ℓ i h w v b r C om d K₀ c₀ := by
  have hp₀ := (by positivity : 0 ≤ 16/om).trans hp'.le
  have ho₁ : om < 1 := by linarith
  obtain ⟨Kg,cg,H,hKg,hcg,hH,hg⟩ := grid_list.{u} ho ho' hp' hc hK
  obtain ⟨Kw,cw,hKw,hcw,hw⟩ := window_tests hp hs hsp ho ho₁ (C₄ := 400)
    (Q := p+4) (by norm_num) (by linarith)
  refine ⟨min 1 (min (1/296) 1), 1+1+(Kw+Kg+1)+1, min (1/2) (min cw cg), H,
    by positivity, by linarith, by positivity, hH,?_⟩
  intro Ω _ P _ N h w v b r C m s R ℓ hmark hh hx hl hu hm hm' hR hRs ht i
  have hh₁ := hH.trans hx
  have hh₀ : 0 ≤ h := zero_le_one.trans hh₁
  have hR' : (R:ℝ) = h + m*(ℓ:ℝ) := by
    rw [hR,NNReal.coe_add, Real.coe_toNNReal _ hh₀, NNReal.coe_mul, NNReal.coe_natCast]
  have hs₀ : (m:Time)*ℓ ≤ s - h.toNNReal := le_tsub_of_add_le_left (hR.symm.trans_le hRs)
  have hbound : (R:ℝ) ≤ h^(p+4) := hR'.trans_le
    (GridRates.radius hp₀ (by linarith) hu hm' (Nat.cast_nonneg _))
  obtain ⟨lg,ug,zg,Fg,tg,eg⟩ := hg (i := i) (s := s) hmark hh₁ hx hl hu hm hm'
    (fun _ _ => ht _) hs₀ tsub_le_self
  obtain ⟨lw,uw,zw,Fw,tw,ew⟩ := hw Ω P N hmark h R s i hh
    (by rw [hR']; exact le_add_of_nonneg_right (by positivity)) hbound hRs
  obtain ⟨lm,um,zm,Fm,tm,em⟩ := mobile_list hmark ho ho₁ hh₁
    ((le_self_add.trans hR.ge).trans hRs) i
  obtain ⟨_,_,_,_,ta,ea⟩ := Cell.Slab.two_lists hh₀ hKw hKg tw tg
  obtain ⟨l,u,z,F,tall,eall⟩ := Cell.Slab.two_lists hh₀ (by norm_num) (by linarith) tm ta
  refine ⟨l,u,z,F,tall,?_⟩
  filter_upwards [eg,ew,(depth_and_good hmark.1).2] with x ex ey hn
  intro hF
  obtain ⟨h₁,h₂⟩ := eall _ hF
  obtain ⟨h₃,h₄⟩ := ea _ h₂
  exact ⟨em _ hn h₁,ey h₃, by simpa only [hR'] using ex h₄⟩

end TetrominoDeposition.Sh.Upright.IntegerContacts

end
