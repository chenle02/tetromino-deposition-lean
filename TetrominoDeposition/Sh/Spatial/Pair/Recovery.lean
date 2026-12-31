/-
Le Chen. E:sh-variance-6, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.Spatial.Pair.Integrate
public import TetrominoDeposition.Sh.Spatial.CountScales

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Filter
open scoped ENNReal

namespace TetrominoDeposition.Sh.AnchorMoment.PairBound

open Graphical
universe u

open Cell.FixedCount (budget tail)

/-- The same speed on the physical spaces, as in Q9a. -/
private lemma speed (h : AnchorSpeedShape.{u}) :
    ∃ v : ℝ, 0 ≤ v ∧ Contacts.OnClocks.{u} v := by
  obtain ⟨g,hg⟩ := h
  refine ⟨max (g 0) 0,le_max_right _ _,?_⟩
  intro Ω _ μ _ N hc
  obtain ⟨he,_,_,_,_,_,_,hl⟩ := hg Ω μ N hc
  rw [he,max_eq_left ((by positivity : 0 ≤ (1:ℝ) + |0|).trans (hl 0))]

/-- Use the screen at the cut itself, in the physical time still
available to the continuation. The rate saving precedes the choice
of the failure exponent, which can be taken arbitrarily small. -/
lemma recovery (ins : Inputs.{u}) :
    ∃ lam : ℝ, 0 < lam ∧ lam < 1 ∧ ∀ om : ℝ, 0 < om → om < lam/4 →
    ∃ P L J D c H : ℝ, 1 ≤ P ∧ 1 ≤ L ∧ 1 ≤ J ∧ 1 ≤ D ∧ 0 < c ∧ 1 ≤ H ∧
      ∀ (Ω : Type u) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (N : Ω → Counts), Clocks μ N → ∀ t : Time, ∀ n : ℕ, 1 ≤ n → ∀ p : ℕ,
        ∀ h : ℝ, H ≤ h → positions μ N t n p h ≤ early μ N t n p h (h^P) +
          (ENNReal.ofReal (L * Real.exp (L*h^(1-lam))) * duration μ N t n p (10^8*h) +
            tail (positions μ N t n p) J D c (1-om) h) := by
  obtain ⟨v,hv,hvel⟩ := speed ins.growth.2.1
  obtain ⟨sp,seg,⟨I,hI,hret⟩,conn⟩ := ins.tests
  obtain ⟨lam,hl,hl',hsites⟩ := Contacts.site_supply hvel hv seg conn hI hret
    (ρ := 1) (A := 10^7) zero_lt_one le_rfl (by norm_num)
  refine ⟨lam,hl,hl',?_⟩
  intro om ho ho'
  have ho₁ : om < 1/4 := by linarith only [ho',hl']
  let q := 16/om + 1
  have hq : 0 ≤ q := by unfold q; positivity
  obtain ⟨C₀,C,K,c,H₁,_,_,hK,hc,_,hsite⟩ := hsites om ho ho'
  obtain ⟨δ,K₀,c₀,H₂,hδ,hK₀,hc₀,_,hscreen⟩ :=
    Contacts.screen_supply pathMaxima scoreMaxima sp ho ho₁ (p := q)
      (by unfold q; linarith) hK hc
  obtain ⟨J,D,c',hJ,hD,hc',hfail⟩ := refund (Redraw.squareRange sp)
    ho (by linarith only [ho₁]) hδ hK₀ hc₀
  let A := max 1500 (max (2*(q+4)) (2*C₀))
  have ha : 1500 ≤ A := le_max_left _ _
  have ha₁ : 1 ≤ A := by linarith only [ha]
  have ha₂ : 2*(q+4) ≤ A := (le_max_left _ _).trans (le_max_right _ _)
  have ha₃ : 2*C₀ ≤ A := (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨L,hL,hfee⟩ := pay_cost ha₁ (sub_pos.mpr hl')
  refine ⟨q+4,L,J,D,c',max 296 (max H₁ H₂),by linarith,hL,hJ,hD,hc',
    (by norm_num : (1:ℝ) ≤ 296).trans (le_max_left _ _),?_⟩
  intro Ω _ μ _ N hN t n hn p h hh
  obtain ⟨hh,h₁,h₂⟩ := (show 296 ≤ h ∧ H₁ ≤ h ∧ H₂ ≤ h by simpa only [max_le_iff] using hh)
  have hh₁ : 1 ≤ h := by linarith only [hh]
  obtain ⟨b,w,l,hlen,hlow,hu,htests⟩ := hsite h h₁
  let m := ⌈h^q⌉₊
  let R := h.toNNReal + (m:Time)*(l:Time)
  have hlℓ : h ≤ ((l:Time):ℝ) := by simpa using hlow
  have huℓ : ((l:Time):ℝ) ≤ h^3 := by simpa using hu
  obtain ⟨_,hm₁,hm₂,hR,hd,hd'⟩ := menu_lengths (m := m) (R := R) hq
    (by linarith only [hh]) huℓ rfl rfl ha ha₂
  have hmark := Contacts.mark_full hN
  obtain ⟨htol,hprice⟩ := menu_cost hlen (zero_le_one.trans hh₁) ha₁ ha₃
  obtain ⟨hb,hb',_,_,hw,_,hbig,_⟩ := hlen
  have hbig' : 10^7*h ≤ b*((l:Time):ℝ) := by simpa using hbig
  refine integrate hN t n p hJ ?_
  intro s hs hst hlong a
  have hRs : R ≤ s := NNReal.coe_le_coe.mp (hR.trans hlong.le)
  have hready := hscreen (s := s) (R := R) hmark hh h₂ hlℓ huℓ hm₁ hm₂ rfl hRs
    (htests Ω μ N hmark)
  exact cut_estimate hN hs hst hn a rfl hRs hh hlℓ hw hv hb hb' hbig' htol hd hd'
    (hfail Ω μ N hN) hready (hfee h _ hh₁ hprice)

end TetrominoDeposition.Sh.AnchorMoment.PairBound
