/-
Le Chen. Square IV.3 and V.3 Chapter 20. Identify the prices on the paired layout on the
sampled negative half.
-/
module

public import TetrominoDeposition.Sh.CutMass.Meetings.Diameter.CutTarget
public import TetrominoDeposition.Sh.PanelLayers.Layer
public import TetrominoDeposition.Sh.PanelLayers.Law

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
namespace TetrominoDeposition.Sh.PanelLayers
open Graphical Shells
open Variables (Scales)
open Diameter (Layout slab eta cutExponent loss)
open PanelBands (sample)

variable {Ω : Type*} {N : Ω → Counts} {ω : Ω × Ω}
  {m : ℕ} {l : Fin m → ℤ × ℤ} {r : Fin m → ℝ} {p : History}
  {a T b x : ℝ}

lemma paired_price (ha : a+T ≤ 0) :
    Ramp.Scores (slab a T (sample N ω)) ((Layout.pairs l).price r) p x ↔
      AnchorPanel.Priced (N ω.2) a T l r p x := by
  constructor
  · rintro ⟨hp,u,⟨i,hi,rfl⟩,hu⟩
    exact ⟨(PanelBands.sample_across ha).mp hp,i,hi.symm,hu⟩
  · rintro ⟨hp,i,hi,hu⟩
    exact ⟨(PanelBands.sample_across ha).mpr hp,r i,⟨i,hi.symm,rfl⟩,hu⟩

lemma paired_near (ha : a+T ≤ 0) :
    Ramp.Contender (slab a T (sample N ω)) ((Layout.pairs l).price r) b p ↔
      AnchorPanel.Near (N ω.2) a T l r b p := by
  unfold Ramp.Contender AnchorPanel.Near
  simp only [paired_price ha]

variable [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {S : Scales} {v K d C M s : ℝ}

def Failure (S : Scales) (v K a s M d : ℝ) (N : Ω → Counts) (ω : Ω × Ω) : Prop :=
  ∃ p : History, p.start ∈ siteWindow 0 (K*S.W (s*M)) ∧ p.finish ∈ siteWindow 0 (K*S.W (s*M)) ∧
    Near (sample N ω) (before a) (after (a+s*M)) v (S.B s) p ∧
    ¬ RangeCost S v s (M^(eta S d)) p

omit [MeasurableSpace Ω] in
lemma bad_pair (ha : a+s*M ≤ 0) (hf : ∀ i,
    |((l i).1:ℝ)| ≤ K*S.W (s*M) ∧ |((l i).2:ℝ)| ≤ K*S.W (s*M))
    (hp : AnchorPanel.Near (N ω.2) a (s*M) l r (S.B s) p)
    (hb : ¬ RangeCost S v s (M^(eta S d)) p) :
    Failure S v K a s M d N ω := by
  have hw (i : Fin m) :
      (l i).1 ∈ siteWindow 0 (K*S.W (s*M)) ∧ (l i).2 ∈ siteWindow 0 (K*S.W (s*M)) := by
    simpa only [siteWindow,mem_ofPred_eq,sub_zero] using hf i
  obtain ⟨h₁,h₂,h₃⟩ := charge N ω v ha hw hp
  exact ⟨p,h₁,h₂,h₃,hb⟩

lemma per_list (ha : a+s*M ≤ 0) (hf : ∀ i,
    |((l i).1:ℝ)| ≤ K*S.W (s*M) ∧ |((l i).2:ℝ)| ≤ K*S.W (s*M))
    (h : (P.prod P).real {ω | Failure S v K a s M d N ω} ≤ M^(-loss 1)) :
    (P.prod P).real {ω | Ramp.Uncontrolled S v a s M d (.pairs l) r (sample N ω)}
      ≤ M^(-loss 1) := by
  refine le_trans (measureReal_mono ?_) h
  rintro ω ⟨p,hp,hb⟩
  exact bad_pair ha hf ((paired_near ha).mp hp) hb

lemma to_spot (ha : a+s*M ≤ 0) (c : Layer)
    (h : (P.prod P).real {ω | Ramp.WideAt a (s*M) (S.B s) (M^d*S.W s) c
      (.pairs l) r (sample N ω)} ≤ C*M^(-cutExponent S d)) :
    P.real {ω | Spot (N ω) a (s*M) (S.B s) (M^d*S.W s) c l r}
      ≤ C*M^(-cutExponent S d) := by
  refine sample_bound ?_ h
  rintro ω ⟨p,q,hp,hq,hc,hd,hw⟩
  exact ⟨p,q,(paired_near ha).mpr hp,(paired_near ha).mpr hq,hc,hd,hw⟩

end TetrominoDeposition.Sh.PanelLayers
