/-
Le Chen. Raise old connections and retain their confinement. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Count.Original
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped ENNReal NNReal Topology

namespace TetrominoDeposition.Shells.Count

open Cell (AxisZ Tag)
open Diameter (splice_restrict)

variable {X Y : AxisZ} {v N r B W C b L h K m n : ℝ} {z z' : Centre} {p q : History}
  {a c : Layer} {f : Rewards} {j : Bool}

lemma other_scale (g : Good v r B W C z b L h X Y) (hk : 1 ≤ K) : C ≤ K+6*C := by
  linarith only [g.large,hk]

lemma other_width (g : Good v r B W C z b L h X Y) (hk : 1 ≤ K) (y : ℝ) :
    siteWindow y (C*W) ⊆ siteWindow y ((K+6*C)*W) := by
  intro i hi
  exact le_trans (show |(i:ℝ)-y| ≤ C*W from hi)
    (mul_le_mul_of_nonneg_right (other_scale g hk) (by linarith only [g.width]))

lemma other_link (g : Good v r B W C z b L h X Y) (hk : 1 ≤ K)
    {y : ℝ} {i k : ℤ} (h : Link v B W C y X a c i k) :
    Link v B W (K+6*C) y Y a c i k := by
  obtain ⟨q,hq,hs⟩ := link_ride h g.replay
  refine ⟨q,⟨hq.path,hq.start,hq.finish⟩,fun d hd => other_width g hk _ (hs _ hd),?_⟩
  have hd := hq.gain
  unfold History.centered at hd
  unfold History.cost
  linarith only [hd,mul_le_mul_of_nonneg_right (other_scale g hk) g.positive.le]

def Traces (N : ℝ) (p q : History) : Prop :=
  ∀ d, IsLayer none d → d ∈ Icc (before 0) (after N) → q.site d = p.site d

lemma trace_on (hp : whole N X p) (hq : whole N Y q)
    (hs : Traces N p q) {d : Layer} (hd : q.On none d) :
    p.On none d ∧ q.site d = p.site d := by
  have hi : d ∈ Icc (before 0) (after N) := by rw [← hq.2.1,← hq.2.2]; exact hd.2
  exact ⟨⟨hd.1,by rw [hp.2.1,hp.2.2]; exact hi⟩,hs d hd.1 hi⟩

lemma other_narrow (g : Good v r B W C z b L h X Y) (hk : 1 ≤ K)
    (o : Original v N r B W C z' X f j m p) (hq : whole N Y q)
    (hs : Traces N p q) : Narrow r W (K+6*C) z' q := by
  intro d hd ht
  obtain ⟨hu,he⟩ := trace_on o.path hq hs hd
  rw [he]
  exact other_width g hk _ (o.band d hu ht)

end TetrominoDeposition.Shells.Count
