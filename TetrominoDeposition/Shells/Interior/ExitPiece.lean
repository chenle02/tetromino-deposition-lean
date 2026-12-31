/-
Le Chen. Cylinder exit comparison. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Interior.ExitReady
public import TetrominoDeposition.Shells.Interior.ExitSite

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Function Filter
open scoped ENNReal NNReal

namespace TetrominoDeposition.Shells.Interior

open Cell (AxisZ Tag)
open Variables (Scales Shape)
open Diameter

/-- On the selected piece only, every connection between inner sites
can be replaced without loss by one inside the cylinder. -/
def ExitPiece (a l y W w : ℝ) (X : AxisZ) : Prop :=
  ∀ q, slab a l X q → q.start ∈ siteWindow y w → q.finish ∈ siteWindow y w →
    ∃ p, Confined a l y W X p ∧ p.start = q.start ∧ p.finish = q.finish ∧ q.reward ≤ p.reward

variable {S : Scales} {v : ℝ → ℝ} {F : Shape} {D d C u ε T l y a b : ℝ} {k : ℕ}
  {p : History} {X : AxisZ} {i j : ℤ}

lemma exit_inner (hd : 0 < d) (hw : 0 < S.W T) (hi : i ∈ siteWindow y ((D-d)*S.W T)) :
    |(i:ℝ)-y| ≤ D*S.W T := by
  change |(i:ℝ)-y| ≤ (D-d)*S.W T at hi
  exact hi.trans (mul_le_mul_of_nonneg_right (by linarith : D-d ≤ D) hw.le)

lemma exit_upper (h : S.Physical v) (hr : ExitReady S F D d C u ε T l k)
    (hu : 1 ≤ u) (hC : 1 ≤ C) (hk : 1 ≤ k)
    (hc : CostComparison S (v 0) F ε C k a T y u X)
    (ha : a ≤ b) (hb : b+l ≤ a+T)
    (hi : i ∈ siteWindow y ((D-d)*S.W T)) (hj : j ∈ siteWindow y ((D-d)*S.W T)) :
    ∃ p, slab b l X p ∧ p.start = i ∧ p.finish = j ∧
      p.cost (v 0) ≤ (1+ε)*F.Φ l ((j:ℝ)-i) + exitError S D C u k*S.B T := by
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
      p.cost (v 0) ≤ (1+ε)*F.Φ (b+l-b) ((j:ℝ)-i) +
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
    (1-ε) * F.Φ (time e-time c) ((j:ℝ)-i) - exitError S D C u k*S.B T ≤ p.cost (v 0) := by
  have hc' : IsLayer none c := hp.1.2.1 ▸ hp.1.1.1
  have he' : IsLayer none e := hp.1.2.2 ▸ hp.1.1.2.1
  have hh := (hc c e hc' he' ha hb ht i j).1 p hp
  exact le_trans (sub_le_sub_left (exit_allowance h (hr.bounds.margin.trans hr.bounds.outer)
    hu hC hk (hr.base.trans hr.short) (by linarith : time e-time c ≤ T) hi) _) hh

end TetrominoDeposition.Shells.Interior
