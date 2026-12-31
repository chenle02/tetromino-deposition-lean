/- Le Chen. B2–B4. From IV.2 at one origin to A4 witnesses at all counted pairs. -/
module

public import TetrominoDeposition.Sh.CutMass.Cover.Levels
public import TetrominoDeposition.Exchange.CutsGrid
@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Filter
open scoped Classical

namespace TetrominoDeposition.Sh.Cuts.Parts

open Graphical Shells Anchor Exchange
open Shells.Variables (Scales radius)

universe u


namespace Cover

open CuttingPlanarity

variable {d : Data} {S : Scales} {d₂ C₅ r D v Z K : ℝ} {ix : Index} {m : Counts}

lemma strip (S : Scales) (ix : Index) (hr : 0 < r) :
    (ix.1 : ℝ)-21*r ≤ (centre S r ix).1 ∧
    (centre S r ix).1+r ≤ (ix.1 : ℝ)-19*r :=
  Exchange.Moments.centre_time (W := S.W r) hr ix.1 ix.2

lemma interior (S : Scales) (hi : ix ∈ band d C₅) (hr : 0 < r) (hu : r ≤ d.n^d₂)
    (hw : 29*d.n^d₂ ≤ Real.sqrt d.n - 1) : Supply.Inside d r (centre S r ix) := by
  obtain ⟨ha,hb⟩ := Finset.mem_Icc.mp (Finset.mem_product.mp hi).1
  have hlo := Int.ceil_le.mp ha
  have hhi := Int.lt_ceil.mp (show ix.1 < ⌈(d.T : ℝ)⌉ by omega)
  obtain ⟨h₁,h₂⟩ := strip S ix hr
  exact ⟨by linarith,by linarith⟩

lemma prefix_apart {p q : History} {a b c : Layer}
    (hp : path m a (post 0) p) (hq : path m a (post 0) q) (hbc : b ≤ c)
    (h : (p.restrict a c).Apart (q.restrict a c) none) :
    (p.restrict a b).Apart (q.restrict a b) none := by
  rintro u ⟨⟨hl,hu⟩,_,he⟩
  change u ∈ Icc a b at hu
  have hh : u ∈ Icc a c := ⟨hu.1,hu.2.trans hbc⟩
  apply h u
  refine ⟨⟨hl,hh⟩,⟨hl,hh⟩,?_⟩
  rw [site_piece hp.1.2.2.2.1 hu, site_piece hq.1.2.2.2.1 hu] at he
  rwa [site_piece hp.1.2.2.2.1 hh, site_piece hq.1.2.2.2.1 hh]

lemma evidence {j : ℕ} (hi : ix ∈ d.pairs D m) (hZ : 1 ≤ Z) (hK : Z ≤ K)
    (hb : 1 ≤ S.B (radius j)) (hD : slack d D ≤ S.B (radius j))
    (hin : Supply.Inside d (radius j) (centre S (radius j) ix))
    (h : Supply.LocalBounds S d m v Z K (radius j) ix) :
    CentreEvent S d m v K j ix := by
  let r := radius j
  let z := centre S r ix
  have hr : 0 < r := by unfold r radius; positivity
  have hb' := zero_lt_one.trans_le hb
  have hw : 0 ≤ S.W r := sq_nonneg _
  have hsw : slack d D ≤ S.W r := hD.trans (show S.B (radius j) ≤ S.B (radius j)^2 by nlinarith)
  obtain ⟨t,ht,ht',f,p,q,hp,hq,hx,hy,ha⟩ := hi
  change p.site (atLayer d t f) = ix.2 at hx
  obtain ⟨move,join⟩ := h hin.1 hin.2
  have near (A : Sources) (u : History) (hu : d.nearWinner m A (slack d D) u)
      {b : ℝ} (hsl : slack d D ≤ b) : d.nearWinner m A b u := by
    obtain ⟨h₁,w,h₂,h₃,h₄⟩ := hu
    exact ⟨h₁,w,h₂,h₃,h₄.trans hsl⟩
  have test (A : Sources) (hA : A ∈ ({d.A,d.right} : Set Sources)) (u : History)
      (hu : d.nearWinner m A (slack d D) u)
      (hvisit : |(u.site (atLayer d t f) : ℝ) - ix.2| ≤ S.W r) :
      AtCentre S d m v K r z.1 z.2 A u := by
    obtain ⟨hf,hc⟩ := move A hA u (near A u hu hD) ⟨t,ht,ht',f,hvisit⟩
    have hcost := mul_le_mul_of_nonneg_right hK hb'.le
    have hwidth := mul_le_mul_of_nonneg_right hK hw
    refine ⟨near A u hu (hD.trans (le_mul_of_one_le_left hb'.le (hZ.trans hK))),
      fun s hs e => (hf s hs e).trans hwidth,(abs_le.mp hc).2.trans hcost,?_⟩
    intro s hs e i hi
    have hl := hf (z.1-2*r) ⟨by unfold z r; unfold r at hr; linarith,by unfold z r; unfold r at hr; linarith⟩ false
    have hh := hf (z.1+2*r) ⟨by unfold z r; unfold r at hr; linarith,by unfold z r; unfold r at hr; linarith⟩ false
    exact ⟨(join s hs e _ i hl hi).1,(join s hs e _ i hh hi).2⟩
  refine ⟨hin.1,hin.2,p,q,test _ (by simp) _ hp (by rw [hx,sub_self,abs_zero]; exact hw),
    test d.right (by simp) _ hq (le_trans hy hsw),prefix_apart hp.1 hq.1 ?_ ha⟩
  have hu : z.1-2*r ≤ t := by unfold z; linarith [ht.1,(strip S ix hr).2]
  have hle := (span_pre (tsub_le_tsub_left (Real.toNNReal_mono hu) d.T)).2.2.1
  cases f
  · exact hle
  · exact hle.trans (pre_le_post _)

end Cover

open Cover

theorem coverFromShells : CoverFromShells.{u} := by
  intro shells g S hg hs C₀ c₀ h₀ hc C₅ D d₁ d₂ J h₅ hD h₁ h₂ h₃ hJ
  obtain ⟨Z,K,hZ,hK,hK',C,n₀,hC,hn₀,h⟩ :=
    shells g S hg hs C₀ c₀ h₀ hc C₅ d₁ d₂ (J+2*C₀) h₅ h₁ h₂ h₃ (by linarith)
  obtain ⟨n₁,hn₁⟩ := eventually_atTop.mp
    ((many h₁ h₂).and ((room h₃).and (Motion.allowance hs h₀ hD h₁)))
  refine ⟨K,hK',6*C₅*C,max n₀ n₁,by positivity,hn₀.trans (le_max_left _ _),?_⟩
  intro Ω _ P _ N hN d hn hd
  obtain ⟨hlo,hhi⟩ := max_le_iff.mp hn
  obtain ⟨hi,hr,ha⟩ := hn₁ _ hhi
  let f := fun ω ix => Frequent (levels d.n d₁ d₂) fun j =>
    Supply.LocalBounds S d (N ω) (g 0) Z K (radius j) ix
  have hfail (ix) (hx : ix ∈ band d C₅) :
      P.real {ω | ¬ f ω ix} ≤ C * d.n^(-(J+2*C₀)) := by
    obtain ⟨E,_,hp,he⟩ := h Ω P N hN d hlo hd ix hx
    exact (measureReal_mono (s₁ := {ω | ¬ f ω ix}) (s₂ := Eᶜ) fun ω hω hmem => hω (he ω hmem)).trans hp
  obtain ⟨E,he,hp,hf⟩ := simultaneous P hC hd h₅ f hfail
  refine ⟨hi.1,E,he,hp,?_⟩
  intro ω hω ix hx hi'
  apply le_trans _ (hf ω hω ix hx)
  apply Nat.mul_le_mul_left
  apply Finset.card_le_card
  intro j hj
  obtain ⟨hj,hbad⟩ := Finset.mem_filter.mp hj
  obtain ⟨hmin,hmax⟩ := radii hd.1 (h₁.trans h₂).le hj
  obtain ⟨hb,hsl⟩ := ha _ d.T.2 hd.2.2.1 _ hmin
  have hint := interior S hx (by unfold radius; positivity) hmax hr
  exact Finset.mem_filter.mpr ⟨hj,fun hloc => hbad (evidence hi' hZ hK hb hsl hint hloc)⟩

end TetrominoDeposition.Sh.Cuts.Parts
