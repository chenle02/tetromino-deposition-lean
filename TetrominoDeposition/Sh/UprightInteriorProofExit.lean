/-
Le Chen. T:sh-order, I10j, P:sh-bar-count V.3. Book, Chapters 16 and 20. Replace an
escaping path with a confined competitor of at least the same payment. Adapted from Shells,
Interior.ExitPiece, Interior.ExitConfined, Interior.ExitOne, Interior.ExitAll.
-/
module

public import TetrominoDeposition.Sh.UprightInteriorProofSplice
public import TetrominoDeposition.Sh.UprightInteriorProofModel

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped ENNReal NNReal

namespace TetrominoDeposition.Shells.Interior.BarIn

open Cell (AxisZ Tag)
open Variables (Scales Shape)
open Diameter

section ExitPiece

/-- On the selected piece only, every connection between inner sites
can be replaced without loss by one inside the cylinder. -/
def ExitPiece (a l y W w : ℝ) (X : AxisZ) : Prop :=
  ∀ q, slab a l X q → q.start ∈ siteWindow y w → q.finish ∈ siteWindow y w →
    ∃ p, Confined a l y W X p ∧ p.start = q.start ∧ p.finish = q.finish ∧ q.barPay ≤ p.barPay

variable {S : Scales} {v : ℝ → ℝ} {F : Shape} {D d C u ε T l y a b : ℝ} {k : ℕ}
  {p : History} {X : AxisZ} {i j : ℤ}

lemma exit_upper (h : S.Physical v) (hr : ExitReady S F D d C u ε T l k)
    (hu : 1 ≤ u) (hC : 1 ≤ C) (hk : 1 ≤ k)
    (hc : CostComparison S (v 0) F ε C k a T y u X)
    (ha : a ≤ b) (hb : b+l ≤ a+T)
    (hi : i ∈ siteWindow y ((D-d)*S.W T)) (hj : j ∈ siteWindow y ((D-d)*S.W T)) :
    ∃ p, slab b l X p ∧ p.start = i ∧ p.finish = j ∧
      p.bandCost (v 0) ≤ (1+ε)*F.Φ l ((j:ℝ)-i) + exitError S D C u k*S.B T := by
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
      p.bandCost (v 0) ≤ (1+ε)*F.Φ (b+l-b) ((j:ℝ)-i) +
        C*S.errB (b+l-b)*(allowance S T y u (b+l-b) i j)^k) at hh
  rw [add_sub_cancel_left] at hh
  obtain ⟨p,⟨hp,hx,hy⟩,he⟩ := hh (hz.trans hr.cone) (hr.allow h hu hC h₁)
  refine ⟨p,hp,hx,hy,he.trans (add_le_add_right ?_ _)⟩
  exact exit_allowance h (hr.bounds.margin.trans hr.bounds.outer) hu hC hk
    (hr.base.trans hr.short) hr.short ((min_le_left _ _).trans h₁)

lemma exit_lower (h : S.Physical v) (hr : ExitReady S F D d C u ε T l k)
    (hu : 1 ≤ u) (hC : 1 ≤ C) (hk : 1 ≤ k)
    (hc : CostComparison S (v 0) F ε C k a T y u X)
    {c e : Layer} (ha : a ≤ time c) (hb : time e ≤ a+T) (ht : time c < time e)
    (hp : Endpoints X none c e i j p)
    (hi : min |(i:ℝ)-y| |(j:ℝ)-y| ≤ D*S.W T) :
    (1-ε) * F.Φ (time e-time c) ((j:ℝ)-i) - exitError S D C u k*S.B T ≤ p.bandCost (v 0) := by
  have hc' : IsLayer none c := hp.1.2.1 ▸ hp.1.1.1
  have he' : IsLayer none e := hp.1.2.2 ▸ hp.1.1.2.1
  have hh := (hc c e hc' he' ha hb ht i j).1 p hp
  exact le_trans (sub_le_sub_left (exit_allowance h (hr.bounds.margin.trans hr.bounds.outer)
    hu hC hk (hr.base.trans hr.short) (by linarith : time e-time c ≤ T) hi) _) hh

end ExitPiece

section ExitConfined

variable {S : Scales} {v : ℝ → ℝ} {F : Shape} {B₀ D d C u ε T l y a b : ℝ}
  {k : ℕ} {p : History} {X : AxisZ}

lemma exit_confined (h : S.Physical v) (hf : F.Valid S v B₀)
    (hr : ExitReady S F D d C u ε T l k) (hu : 1 ≤ u) (hC : 1 ≤ C) (hk : 1 ≤ k)
    (hc : CostComparison S (v 0) F ε C k a T y u X)
    (ha : a ≤ b) (hb : b+l ≤ a+T) (hX : Cutting X)
    (h₁ : ∀ z, ¬ Launch X b z) (h₂ : ∀ z, ¬ Launch X (b+l) z)
    (hp : slab b l X p)
    (hi : p.start ∈ siteWindow y ((D-d)*S.W T)) (hj : p.finish ∈ siteWindow y ((D-d)*S.W T))
    (he : p.bandCost (v 0) ≤ (1+ε)*F.Φ l ((p.finish:ℝ)-p.start) +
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
  have hL := exit_lower h hr hu hC hk hc (by rwa [hv]) (ht.le.trans hb)
    (by rwa [hv]) ⟨hl₁,hl₂.trans (splice_start hX hp.1).symm,hl₃⟩
    ((min_le_left _ _).trans (exit_inner hr.bounds.margin hr.bounds.width hi))
  have hR := exit_lower h hr hu hC hk hc (ha.trans hl.le) (by rwa [hw])
    (by rwa [hw]) (j := p.finish) ⟨hr₁,hr₂,hr₃⟩
    ((min_le_right _ _).trans (exit_inner hr.bounds.margin hr.bounds.width hj))
  have hd := hr.bounds.split hf (s := time c-time p.first) (s' := time p.last-time c)
    (by linarith) (by linarith) (by linarith)
    (i := (p.start:ℝ)) (j := (p.finish:ℝ)) (y := y) hi hj hout
  have hsum : p.bandCost (v 0) =
      (p.restrict p.first c).bandCost (v 0) + (p.restrict c p.last).bandCost (v 0) := by
    simp only [cost_eq,History.duration,splice_reward_cut hX hp.1 hc']
    dsimp only [History.restrict]
    ring
  linarith only [he,hd,hL,hR,hsum,mul_pos hr.bounds.noise hr.bounds.height]

end ExitConfined

section ExitOne

variable {S : Scales} {v : ℝ → ℝ} {F : Shape} {B₀ D d C u ε T l y a b : ℝ}
  {k : ℕ} {X : AxisZ}

lemma exit_one (h : S.Physical v) (hf : F.Valid S v B₀)
    (hr : ExitReady S F D d C u ε T l k) (hu : 1 ≤ u) (hC : 1 ≤ C) (hk : 1 ≤ k)
    (hc : CostComparison S (v 0) F ε C k a T y u X)
    (ha : a ≤ b) (hb : b+l ≤ a+T) (hX : Cutting X)
    (h₁ : ∀ z, ¬ Launch X b z) (h₂ : ∀ z, ¬ Launch X (b+l) z) :
    ExitPiece b l y (D*S.W T) ((D-d)*S.W T) X := by
  intro q hq hi hj
  by_cases hconf : q.Confined none (siteWindow y (D*S.W T))
  · exact ⟨q,⟨hq,hconf⟩,rfl,rfl,le_rfl⟩
  obtain ⟨p,hp,hx,hy,he⟩ := exit_upper h hr hu hC hk hc ha hb hi hj
  have hp' := exit_confined h hf hr hu hC hk hc ha hb hX h₁ h₂ hp
    (hx.symm ▸ hi) (hy.symm ▸ hj) (by rw [hx,hy]; exact he)
  refine ⟨p,⟨hp,hp'⟩,hx,hy,?_⟩
  have hlt := lt_of_not_ge (fun hq' => hconf
    (exit_confined h hf hr hu hC hk hc ha hb hX h₁ h₂ hq hi hj hq'))
  have hh := he.trans hlt.le
  simp only [cost_eq,History.duration,hp.2.1,hp.2.2,hq.2.1,hq.2.2,
    sub_le_sub_iff_left] at hh
  exact hh

end ExitOne

section ExitAll

variable {Ω : Type*} [MeasurableSpace Ω] (D : Data Ω)

/-- One event controls exits from all pieces. The tail allowance is
chosen before the number of pieces. -/
lemma exit_all (hq : Quiet D) (hc : Costs D.law D.read D.S D.vel)
    {A d δ : ℝ} (hd : 0 < d) (hA : d < A) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ T : ℝ in atTop, ∀ a : ℝ, ∀ y : ℤ,
      D.law.real {ω | ¬ ∀ i : Fin n, ExitPiece (edge a (T/n) i) (T/n) y (A*D.W T)
        ((A-d)*D.W T) (D.read ω)} ≤ δ := by
  obtain ⟨B₀,_,hc⟩ := hc
  obtain ⟨ε,he,hε⟩ := exit_epsilon hd hA
  obtain ⟨F,C,k,hf,hC,hk,hcost⟩ := hc ε he
  obtain ⟨u,hu,he'⟩ := exit_tail hC hδ
  filter_upwards [eventually_gt_atTop 0,exit_ready D.physical hf hd hA hu hC he hε k]
    with n hn hr
  filter_upwards [hr] with T ht
  intro a y
  have hT := ht.base.trans ht.short
  have hz : 0 < T/n := zero_lt_one.trans_le (D.physical.t₀_ge.trans ht.base)
  have hw : ∀ᵐ ω ∂D.law, ∀ i : Fin n, (∀ z, ¬ Launch (D.read ω) (edge a (T/n) i) z) ∧
      ∀ z, ¬ Launch (D.read ω) (edge a (T/n) i + T/n) z :=
    ae_all_iff.mpr fun i => (hq _).and (hq _)
  refine le_trans ?_ ((hcost T hT a y u hu).trans he')
  apply ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [D.support,hw] with ω hω h₁ h'
  intro hc'
  apply h'
  intro i
  obtain ⟨hl,hr⟩ := edge_range (a := a) hz.le
    (mul_div_cancel₀ T (by positivity : (n:ℝ) ≠ 0)) i
  exact exit_one D.physical hf ht hu hC hk hc' hl hr (D.cut _ hω.1) (h₁ i).1 (h₁ i).2

end ExitAll

end TetrominoDeposition.Shells.Interior.BarIn
