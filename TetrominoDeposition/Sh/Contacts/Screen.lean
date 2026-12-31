/-
Le Chen. T:sh-order. Combine the movement, regularity and successful-slab tests
before observing the old history. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.Contacts.WindowTests
public import TetrominoDeposition.Sh.Contacts.GridList
public import TetrominoDeposition.Sh.Contacts.Silence
public import TetrominoDeposition.Cell.SlabTwoLists

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set
open scoped ENNReal

namespace TetrominoDeposition.Sh.Contacts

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

lemma screen_supply (hp : PathMaxima) (hs : ScoreMaxima) (hsp : AnchorSpatial.{u})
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

end TetrominoDeposition.Sh.Contacts
