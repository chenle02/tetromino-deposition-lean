/-
Le Chen. T:sh-order, I13 R1. L:sh-i13. The two lists, all radii and the spatial cut
bound. Adapts Sh.PositiveCuts.Range and Sh.UprightRefillProofScores. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.UprightPositiveCutsProofDensity
public import TetrominoDeposition.Shells.Variables.Counting

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Function
open scoped Classical NNReal ENNReal Topology

namespace TetrominoDeposition.Sh.Upright.Refill.First

open Graphical (Time Counts Clocks good)
open Shells Cuts
open Shells.Variables (Scales radius)
open Exchange (Cut cuts bulk sixOptions)
open Anchor (pre post)
universe u v

variable {S : Scales} {d : Data} {m : Counts} {o : Cut}

def group (d : Data) (J : Bool) : Ordered.Offers :=
  if J then d.list else ⟨1,one_pos,fun _ => d.list.j,fun _ => 0,d.list.j⟩

lemma paid {p : History} {A : Ordered.Offers} {h : ℝ} :
    scored (Free A.site A.offer) p h ↔ ∃ i, p.start = A.site i ∧ h = A.offer i + pay p := by
  constructor
  · rintro ⟨v,⟨s,t,⟨k,hs,ho⟩,ht,hv⟩,ha⟩
    have : (0:ℝ) = t := WithBot.coe_injective ht
    exact ⟨k,hs.symm,by rw [ha,hv,← this,add_zero,ho]⟩
  rintro ⟨k,hs,ha⟩
  exact ⟨_,⟨_,0,⟨k,hs.symm,rfl⟩,rfl,(add_zero _).symm⟩,ha⟩

lemma offers (d : Data) (m : Counts) (o : Cut) (J : Bool) :
    (d.atCut m o).offers J = Free (group d J).site (group d J).offer := by cases J <;> rfl

lemma radius_bounds {ρ : ℝ} (hr : 0 < ρ) (hρ : ρ < 1/2) {n : ℝ} (hn : 1 ≤ n)
    {j : ℕ} (hj : j ∈ scales ρ n) :
    n^(1-ρ/2) ≤ radius j ∧ radius j ≤ n ∧ n^(1/2 : ℝ) ≤ radius j := by
  have h := (Variables.mem_indices (d := 1-ρ/2) (e := 1-ρ/4) (by linarith)
    (by linarith) hn j).mp hj
  refine ⟨h.1,h.2.trans ?_,le_trans ?_ h.1⟩
  · exact Real.rpow_le_self_of_one_le hn (by linarith)
  · exact Real.rpow_le_rpow_of_exponent_le hn (by linarith)

lemma sites (hd : d.Allowed S 4 (1/4)) (hW : 0 ≤ S.W d.n)
    (hb : 4*d.n^d.a*S.W d.n ≤ (d.H : ℝ)^2) :
    ∀ J : Bool, ∀ i, |((group d J).site i : ℝ)| ≤ (d.H : ℝ)^2 := by
  have hj : (d.list.j : ℝ) ∈ Icc 0 (4*d.n^d.a*S.W d.n) := by
    rcases hd.2.2.2.2.1 with h|⟨k,h⟩
    · have hn := hd.1
      rw [h,Int.cast_zero]
      exact ⟨le_rfl,by positivity⟩
    · obtain ⟨h1,_,h2⟩ := hd.2.2.2.2.2 k
      rw [h] at h1 h2
      exact ⟨by exact_mod_cast h1.le,by simpa using h2⟩
  intro J i
  have hj' := hj.2.trans hb
  cases J
  case true =>
    obtain ⟨h1,_,h2⟩ := hd.2.2.2.2.2 i
    change |(d.list.site i : ℝ)| ≤ _
    have h3 : (d.list.site i : ℝ) < d.list.j := by exact_mod_cast h1
    rw [abs_le]
    constructor <;> linarith [hj.1]
  case false =>
    change |(d.list.j : ℝ)| ≤ _
    rwa [abs_of_nonneg hj.1]

lemma contributes_near {C b : ℝ} (hw : Supported d m C b)
    (ho : contributes d m o) : |(o.2 : ℝ)| ≤ C*d.H := by
  obtain ⟨h,_,_,_,_,⟨p,_,hp,_,_⟩,_⟩ := hw.at_cut o ho
  obtain ⟨hq,hf,_,hs,_⟩ := hp.2.2.1
  rw [offers] at hs
  obtain ⟨k,hk,_⟩ := paid.mp hs
  have he := h.2.2.1 _ hq (Or.inr ⟨k,hk.symm⟩)
  rw [hf] at he
  exact he

end TetrominoDeposition.Sh.Upright.Refill.First
