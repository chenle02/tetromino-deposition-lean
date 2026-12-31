/-
Le Chen. Square V.3 exit comparison on one subinterval. Adapted from
Shells/Interior/{ExitPiece,ExitConfined,ExitOne}. Book, Chapters 16 and 20. Replace the
one-cell reward with payment for every anchor decision.
-/
module

public import TetrominoDeposition.Shells.Interior.ExitOne
public import TetrominoDeposition.Sh.AnchorSlabCostsTarget
public import TetrominoDeposition.Sh.Anchor.Base
public import TetrominoDeposition.Sh.PanelBands.Sample
public import TetrominoDeposition.Shells.Interior.SpatialLaw

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Filter Function
open scoped Classical ENNReal NNReal

namespace TetrominoDeposition.Sh.AnchorCylinder.Exit
open Shells Shells.Interior Shells.Diameter
open Cell (AxisZ)
open Variables (Scales Shape)
open Anchor (pay pay_join)
open SlabCost (cost)

variable {S : Scales} {v : ℝ → ℝ} {F : Shape} {B₀ D d C u ε T l y a b : ℝ}
  {k : ℕ} {p : History} {X : AxisZ} {i j : ℤ}

lemma square_exit_upper (h : S.Physical v) (hr : ExitReady S F D d C u ε T l k)
    (hu : 1 ≤ u) (hC : 1 ≤ C) (hk : 1 ≤ k)
    (hc : SlabCost.Comparison S (v 0) F ε C k a T y u X)
    (ha : a ≤ b) (hb : b+l ≤ a+T)
    (hi : i ∈ siteWindow y ((D-d)*S.W T)) (hj : j ∈ siteWindow y ((D-d)*S.W T)) :
    ∃ p, slab b l X p ∧ p.start = i ∧ p.finish = j ∧
      cost (v 0) p ≤ (1+ε)*F.Φ l ((j:ℝ)-i) + exitError S D C u k*S.B T := by
  have hl := zero_lt_one.trans_le (h.t₀_ge.trans hr.base)
  have h₁ := exit_inner hr.bounds.margin hr.bounds.width hi
  have h₂ := exit_inner hr.bounds.margin hr.bounds.width hj
  have hz : |(j:ℝ)-i| ≤ 2*D*S.W T := by
    obtain ⟨h₃,h₄⟩ := abs_le.mp h₁
    obtain ⟨h₅,h₆⟩ := abs_le.mp h₂
    exact abs_le.mpr (by constructor <;> linarith)
  have hh := (hc (before b) (after (b+l)) (.inl rfl) (.inr (.inl rfl))
    ha hb (show b < b+l by linarith) i j).2
  change (|(j:ℝ)-i| ≤ F.q * (b+l-b) → C*(allowance S T y u (b+l-b) i j)^k ≤ b+l-b →
    ∃ p, Endpoints X none (before b) (after (b+l)) i j p ∧
      cost (v 0) p ≤ (1+ε)*F.Φ (b+l-b) ((j:ℝ)-i) +
        C*S.errB (b+l-b)*(allowance S T y u (b+l-b) i j)^k) at hh
  rw [add_sub_cancel_left] at hh
  obtain ⟨p,⟨hp,hx,hy⟩,he⟩ := hh (hz.trans hr.cone) (hr.allow h hu hC h₁)
  refine ⟨p,hp,hx,hy,he.trans (add_le_add_right ?_ _)⟩
  exact exit_allowance h (hr.bounds.margin.trans hr.bounds.outer) hu hC hk
    (hr.base.trans hr.short) hr.short ((min_le_left _ _).trans h₁)

lemma square_exit_lower (h : S.Physical v) (hr : ExitReady S F D d C u ε T l k)
    (hu : 1 ≤ u) (hC : 1 ≤ C) (hk : 1 ≤ k)
    (hc : SlabCost.Comparison S (v 0) F ε C k a T y u X)
    {c e : Layer} (ha : a ≤ time c) (hb : time e ≤ a+T) (ht : time c < time e)
    (hp : Endpoints X none c e i j p)
    (hi : min |(i:ℝ)-y| |(j:ℝ)-y| ≤ D*S.W T) :
    (1-ε) * F.Φ (time e-time c) ((j:ℝ)-i) - exitError S D C u k*S.B T ≤ cost (v 0) p := by
  have hc' : IsLayer none c := hp.1.2.1 ▸ hp.1.1.1
  have he' : IsLayer none e := hp.1.2.2 ▸ hp.1.1.2.1
  have hh := (hc c e hc' he' ha hb ht i j).1 p hp
  exact le_trans (sub_le_sub_left (exit_allowance h (hr.bounds.margin.trans hr.bounds.outer)
    hu hC hk (hr.base.trans hr.short) (by linarith : time e-time c ≤ T) hi) _) hh

lemma square_exit_confined (h : S.Physical v) (hf : F.Valid S v B₀)
    (hr : ExitReady S F D d C u ε T l k) (hu : 1 ≤ u) (hC : 1 ≤ C) (hk : 1 ≤ k)
    (hc : SlabCost.Comparison S (v 0) F ε C k a T y u X)
    (ha : a ≤ b) (hb : b+l ≤ a+T) (hX : Cutting X)
    (h₁ : ∀ z, ¬ Launch X b z) (h₂ : ∀ z, ¬ Launch X (b+l) z)
    (hp : slab b l X p)
    (hi : p.start ∈ siteWindow y ((D-d)*S.W T)) (hj : p.finish ∈ siteWindow y ((D-d)*S.W T))
    (he : cost (v 0) p ≤ (1+ε)*F.Φ l ((p.finish:ℝ)-p.start) +
      exitError S D C u k*S.B T) : p.Confined none (siteWindow y (D*S.W T)) := by
  by_contra hex
  obtain ⟨c,hc',hl,ht,hout⟩ := exit_site hX hp h₁ h₂ hr.bounds.margin hr.bounds.width hi hj hex
  have hb' := hp.2.1
  have he' := hp.2.2
  have hv : time p.first = b := congrArg time hb'
  have hw : time p.last = b+l := congrArg time he'
  obtain ⟨hl₁,hl₂,hl₃⟩ := splice_restrict hX hp.1 hp.1.1 hc'.1
    ⟨le_rfl,hc'.2.1,hc'.2.2⟩
  obtain ⟨hr₁,hr₂,hr₃⟩ := splice_restrict hX hp.1 hc'.1 hp.1.2.1
    ⟨hc'.2.1,hc'.2.2,le_rfl⟩
  have hL := square_exit_lower h hr hu hC hk hc (by rwa [hv]) (ht.le.trans hb)
    (by rwa [hv]) ⟨hl₁,hl₂.trans (splice_start hX hp.1).symm,hl₃⟩
    ((min_le_left _ _).trans (exit_inner hr.bounds.margin hr.bounds.width hi))
  have hR := square_exit_lower h hr hu hC hk hc (ha.trans hl.le) (by rwa [hw])
    (by rwa [hw]) (j := p.finish) ⟨hr₁,hr₂,hr₃⟩
    ((min_le_right _ _).trans (exit_inner hr.bounds.margin hr.bounds.width hj))
  have hd := hr.bounds.split hf (s := time c-time p.first) (s' := time p.last-time c)
    (by linarith) (by linarith) (by linarith)
    (i := (p.start:ℝ)) (j := (p.finish:ℝ)) (y := y) hi hj hout
  have hsum : cost (v 0) p =
      cost (v 0) (p.restrict p.first c) + cost (v 0) (p.restrict c p.last) := by
    have hadd := (congrArg pay (hX.2.1 p none hp.1 c hc')).symm.trans (pay_join _ _)
    simp only [SlabCost.cost,History.duration,hadd]
    dsimp only [History.restrict]
    ring
  linarith only [he,hd,hL,hR,hsum,mul_pos hr.bounds.noise hr.bounds.height]

lemma square_exit_one (h : S.Physical v) (hf : F.Valid S v B₀)
    (hr : ExitReady S F D d C u ε T l k) (hu : 1 ≤ u) (hC : 1 ≤ C) (hk : 1 ≤ k)
    (hc : SlabCost.Comparison S (v 0) F ε C k a T y u X)
    (ha : a ≤ b) (hb : b+l ≤ a+T) (hX : Cutting X)
    (h₁ : ∀ z, ¬ Launch X b z) (h₂ : ∀ z, ¬ Launch X (b+l) z) :
    ∀ q, slab b l X q → q.start ∈ siteWindow y ((D-d)*S.W T) →
      q.finish ∈ siteWindow y ((D-d)*S.W T) →
      ∃ p, Confined b l y (D*S.W T) X p ∧ p.start = q.start ∧ p.finish = q.finish ∧
        pay q ≤ pay p := by
  intro q hq hi hj
  by_cases hconf : q.Confined none (siteWindow y (D*S.W T))
  · exact ⟨q,⟨hq,hconf⟩,rfl,rfl,le_rfl⟩
  obtain ⟨p,hp,hx,hy,he⟩ := square_exit_upper h hr hu hC hk hc ha hb hi hj
  have hp' := square_exit_confined h hf hr hu hC hk hc ha hb hX h₁ h₂ hp
    (hx.symm ▸ hi) (hy.symm ▸ hj) (by rw [hx,hy]; exact he)
  refine ⟨p,⟨hp,hp'⟩,hx,hy,?_⟩
  have hlt := lt_of_not_ge (fun hq' => hconf
    (square_exit_confined h hf hr hu hC hk hc ha hb hX h₁ h₂ hq hi hj hq'))
  have hh := he.trans hlt.le
  simp only [SlabCost.cost,History.duration,hp.2.1,hp.2.2,hq.2.1,hq.2.2,
    sub_le_sub_iff_left] at hh
  exact hh

open Graphical
universe u

def Clear (n : Counts) (b l y W w : ℝ) : Prop :=
  ∀ q, Anchor.path n (before b) (after (b+l)) q →
    q.start ∈ siteWindow y w → q.finish ∈ siteWindow y w →
    ∃ p, Anchor.path n (before b) (after (b+l)) p ∧ p.Confined none (siteWindow y W) ∧
      p.start = q.start ∧ p.finish = q.finish ∧ pay q ≤ pay p

/-- At one scale T each slab event serves every one of a prescribed
finite set of subintervals. Only the deterministic faces need quietness. -/
lemma clear_slab (hc : AnchorSlabCosts.{u}) (hv : Cuts.Speed.{u} v) (hs : S.Physical v)
    {δ : ℝ} (hd : 1 < D) (hδ : 0 < δ) :
    ∀ᶠ m : ℕ in atTop, ∀ᶠ T : ℝ in atTop, ∀ a y : ℝ, a+T ≤ 0 →
      ∀ (k : ℕ) (t : Fin k → ℝ),
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (N : Ω → Counts), Clocks P N →
          P.real {ω | ∃ i, a ≤ t i ∧ t i + T/m ≤ a+T ∧
            ¬ Clear (N ω) (t i) (T/m) y (D*S.W T) ((D-1)*S.W T)} ≤ δ := by
  obtain ⟨ε,hε,hgap⟩ := exit_epsilon zero_lt_one hd
  obtain ⟨_,B,hB,hcmp⟩ := hc v S hv hs
  obtain ⟨F,C,j,hF,hC,hj,hcost⟩ := hcmp ε hε
  obtain ⟨u₀,hu,hprob⟩ := exit_tail hC hδ
  filter_upwards [exit_ready hs hF zero_lt_one hd hu hC hε hgap j] with m hm
  filter_upwards [hm,eventually_ge_atTop 1] with T hr hT
  intro a y ha k t Ω _ P _ N hN
  obtain ⟨E,_,_,hE,hcp⟩ := hcost T hT a y u₀ hu Ω P N hN
  let V := {ω | ∃ i, a ≤ t i ∧ t i + T/m ≤ a+T ∧
    ¬ Clear (N ω) (t i) (T/m) y (D*S.W T) ((D-1)*S.W T)}
  have he : P.real V = (P.prod P).real (univ ×ˢ V) := by
    simp [measureReal_prod_prod]
  refine he.trans_le (le_trans ?_ (hE.trans hprob))
  apply ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  have h := Anchor.full_marked hN
  filter_upwards [(PanelBands.gridData hN).reg,quiet_line h a,quiet_line h (a+T),
    ae_all_iff.mpr (fun i => quiet_line h (t i)),
    ae_all_iff.mpr (fun i => quiet_line h (t i + T/m))] with w hX h₁ h₂ h₃ h₄
  rintro ⟨_,i,hi,ht,hfail⟩ hw
  have hc' := hcp _ hX (fun z => ⟨h₁ z,h₂ z⟩) hw
  have hb := ht.trans ha
  apply hfail
  intro q hq hx hy
  obtain ⟨p,⟨hp,hroom⟩,hf,hg,hpay⟩ := square_exit_one hs hF hr hu hC hj hc' hi ht
    (CuttingPlanarity.cutting _) (h₃ i) (h₄ i) q
    ((PanelBands.sample_across (N := N) (w := w) hb).mpr hq) hx hy
  exact ⟨p,(PanelBands.sample_across (N := N) (w := w) hb).mp hp,hroom,hf,hg,hpay⟩

end TetrominoDeposition.Sh.AnchorCylinder.Exit
