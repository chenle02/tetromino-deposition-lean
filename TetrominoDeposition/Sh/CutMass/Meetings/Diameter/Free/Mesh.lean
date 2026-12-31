/- Le Chen. IV.3. Pass from the deterministic cut to all layers. Book, Chapters 16 and 20. -/
module

public import TetrominoDeposition.Sh.CutMass.Meetings.Diameter.Free.Sample
public import TetrominoDeposition.Shells.Diameter.MeshLayer
public import TetrominoDeposition.Shells.Diameter.MeshScale
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Filter
open scoped NNReal ENNReal

namespace TetrominoDeposition.Sh.Cuts.Parts.Supply.Meetings.Free

open Graphical Shells Anchor
open Shells.Variables (Scales)
open Shells.Diameter

universe u

/- Adapt Shells.Diameter.MeshTransfer and Mesh to square contender scores.
Every site comparison still uses the original history, including both faces. -/
def wide {n : ℕ} (a T b w : ℝ) (l : Layout n) (r : Fin n → ℝ) (X : Cell.AxisZ) : Prop :=
  ∃ c, Ramp.WideAt a T b w c l r X

section Transfer

variable {S : Scales} {v s A a T L b w W : ℝ} {n N : ℕ}
  {X : Cell.AxisZ} {l : Layout n} {r : Fin n → ℝ}

lemma on_slab {p : History} (h : Ramp.Contender (slab a T X) (l.price r) b p) :
    slab a T X p :=
  let ⟨_,_,h',_,_⟩ := h
  h'.1
lemma to_mesh (hN : 1 ≤ N) (hL : 0 < L) (hT : N*L = T) (hs : s ≤ L)
    (hw : w + 2*(A*S.W L) ≤ W)
    (h : ∀ p, Ramp.Contender (slab a T X) (l.price r) b p → Ramp.RangeCost S v s A p)
    (he : wide a T b W l r X) :
    ∃ j < N, Ramp.WideAt a T b w (meshLeft a L j) l r X ∨ Ramp.WideAt a T b w (meshRight a L j) l r X := by
  obtain ⟨c,p,q,hp,hq,hpc,hqc,hd⟩ := he
  obtain ⟨j,hj,hc⟩ := mesh_cover hN hT ((slab_on (on_slab hp)).mp hpc).2
  obtain ⟨hl,hg,hu⟩ := mesh_faces a hL hT hj
  have move (z : History) (hz : Ramp.Contender (slab a T X) (l.price r) b z) (hzc : z.On none c)
      (f : Layer) (hf : IsLayer none f) (hf' : f ∈ Icc (meshLeft a L j) (meshRight a L j)) :
      z.On none f ∧ |(z.site c:ℝ) - z.site f| ≤ A*S.W L := by
    have ho := (slab_on (on_slab hz) (c := f)).mpr ⟨hf,hl.trans hf'.1,hf'.2.trans hu⟩
    have h₁ : z.On none (meshLeft a L j) :=
      (slab_on (on_slab hz)).mpr ⟨.inl rfl,hl,hg.trans hu⟩
    have h₂ : z.On none (meshRight a L j) :=
      (slab_on (on_slab hz)).mpr ⟨.inr (.inl rfl),hl.trans hg,hu⟩
    have hb := h z hz _ _ h₁ h₂ hg
    rw [mesh_span] at hb
    exact ⟨ho,(hb hs).2 c f hzc ho hc hf'⟩
  have lift (f : Layer) (hf : IsLayer none f) (hf' : f ∈ Icc (meshLeft a L j) (meshRight a L j)) :
      Ramp.WideAt a T b w f l r X := by
    obtain ⟨h₁,hu₁⟩ := move p hp hpc f hf hf'
    obtain ⟨h₂,hu₂⟩ := move q hq hqc f hf hf'
    refine ⟨p,q,hp,hq,h₁,h₂,?_⟩
    rw [abs_sub_comm] at hu₂
    linarith only [hw,hd,hu₁,hu₂,abs_sub_le (p.site c:ℝ) (p.site f) (q.site c),
      abs_sub_le (p.site f:ℝ) (q.site f) (q.site c)]
  refine ⟨j,hj,?_⟩
  by_cases he : c = meshRight a L j
  · exact .inr (lift _ (.inr (.inl rfl)) ⟨hg,le_rfl⟩)
  · exact .inl (lift _ (.inl rfl) ⟨le_rfl,hg⟩)

end Transfer

variable {Ω : Type u} [MeasurableSpace Ω]

lemma mesh {S : Scales} {g : ℝ → ℝ} (hsphys : S.Physical g) (P : Measure Ω)
    [IsProbabilityMeasure P] (X : Ω → Cell.AxisZ) {d C : ℝ} (hd : d ∈ Ioo (0:ℝ) (min S.a (1/4))) (hC : 1 ≤ C) :
    ∀ᶠ M : ℝ in atTop, ∀ s : ℝ, S.t₀ ≤ s → ∀ a : ℝ, ∀ n : ℕ,
      ∀ l : Layout n, ∀ r : Fin n → ℝ,
      P.real {ω | ∃ p, Ramp.Contender (slab a (s*M) (X ω)) (l.price r) (S.B s) p ∧
        ¬ Ramp.RangeCost S (g 0) s (M^(Diameter.eta S d)) p} ≤ M^(-1:ℝ) →
      (∀ c ∈ Icc (before a) (after (a+s*M)), IsLayer none c →
        P.real {ω | Ramp.WideAt a (s*M) (S.B s) (M^d*S.W s) c l r (X ω)} ≤
          C*M^(-cutExponent S d)) →
      P.real {ω | wide a (s*M) (S.B s)
        (M^(-meshExponent S d)*S.W (s*M)) l r (X ω)} ≤
        (1+4*C)*M^(-meshExponent S d) := by
  filter_upwards [mesh_ready hsphys hd] with M hr
  intro s hs a n l r hb hu
  obtain ⟨L,hl,hT,hw⟩ := hr.scale hsphys hd hs
  have hL := zero_lt_one.trans_le (hsphys.t₀_ge.trans (hs.trans hl))
  have hn := (hr.count hsphys hd).1
  let N := meshCount S M d
  let B := {ω | ∃ p, Ramp.Contender (slab a (s*M) (X ω)) (l.price r) (S.B s) p ∧
    ¬ Ramp.RangeCost S (g 0) s (M^(Diameter.eta S d)) p}
  let E := fun c => {ω | Ramp.WideAt a (s*M) (S.B s) (M^d*S.W s) c l r (X ω)}
  let F := fun j => E (meshLeft a L j) ∪ E (meshRight a L j)
  have hf : ∀ j ∈ Finset.range N, P.real (F j) ≤ 2*(C*M^(-cutExponent S d)) := by
    intro j hj
    obtain ⟨hl,hg,hu'⟩ := mesh_faces a hL hT (Finset.mem_range.mp hj)
    rw [two_mul]
    exact (measureReal_union_le _ _).trans (add_le_add
      (hu _ ⟨hl,hg.trans hu'⟩ (.inl rfl)) (hu _ ⟨hl.trans hg,hu'⟩ (.inr (.inl rfl))))
  refine le_trans (b := P.real (B ∪ ⋃ j ∈ Finset.range N, F j)) (measureReal_mono ?_) ?_
  · intro ω he
    by_cases h : ω ∈ B
    · exact .inl h
    · have hh (p : History) (hp : Ramp.Contender (slab a (s*M) (X ω)) (l.price r) (S.B s) p) :
          Ramp.RangeCost S (g 0) s (M^(Diameter.eta S d)) p :=
        Classical.byContradiction fun hg => h ⟨p,hp,hg⟩
      obtain ⟨j,hj,he'⟩ := to_mesh hn hL hT hl hw hh he
      exact .inr (mem_iUnion₂.mpr ⟨j,Finset.mem_range.mpr hj,he'⟩)
  · refine (measureReal_union_le _ _).trans ((add_le_add hb ?_).trans (hr.loss hsphys hd hC))
    refine (measureReal_biUnion_finset_le (Finset.range N) F).trans
      ((Finset.sum_le_sum hf).trans_eq ?_)
    rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]

end TetrominoDeposition.Sh.Cuts.Parts.Supply.Meetings.Free
