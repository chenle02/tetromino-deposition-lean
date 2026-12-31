/-
Le Chen. Cylinder exit comparison. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Interior.ExitPiece

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Function Filter
open scoped ENNReal NNReal

namespace TetrominoDeposition.Shells.Interior

open Cell (AxisZ Tag)
open Variables (Scales Shape)
open Diameter

variable {S : Scales} {v : ℝ → ℝ} {F : Shape} {B₀ D d C u ε T l y a b : ℝ}
  {k : ℕ} {p : History} {X : AxisZ}

lemma exit_confined (h : S.Physical v) (hf : F.Valid S v B₀)
    (hr : ExitReady S F D d C u ε T l k) (hu : 1 ≤ u) (hC : 1 ≤ C) (hk : 1 ≤ k)
    (hc : CostComparison S (v 0) F ε C k a T y u X)
    (ha : a ≤ b) (hb : b+l ≤ a+T) (hX : Cutting X)
    (h₁ : ∀ z, ¬ Launch X b z) (h₂ : ∀ z, ¬ Launch X (b+l) z)
    (hp : slab b l X p)
    (hi : p.start ∈ siteWindow y ((D-d)*S.W T)) (hj : p.finish ∈ siteWindow y ((D-d)*S.W T))
    (he : p.cost (v 0) ≤ (1+ε)*F.Φ l ((p.finish:ℝ)-p.start) +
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
  have hsum : p.cost (v 0) =
      (p.restrict p.first c).cost (v 0) + (p.restrict c p.last).cost (v 0) := by
    simp only [History.cost,History.duration,splice_reward_cut hX hp.1 hc',Int.cast_add]
    dsimp only [History.restrict]
    ring
  linarith only [he,hd,hL,hR,hsum,mul_pos hr.bounds.noise hr.bounds.height]

end TetrominoDeposition.Shells.Interior
