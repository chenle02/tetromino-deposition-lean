/-
Le Chen. Bound the two exterior scores using different intermediate points. Book, Chapter
16.
-/
module

public import TetrominoDeposition.Shells.Count.Original
public import TetrominoDeposition.Shells.Count.ExcDecompose
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal

namespace TetrominoDeposition.Shells.Count

open Cell (AxisZ Tag)

open Diameter

variable {X Y : AxisZ} {v N r B W C b L h K : ℝ} {z : Centre} {p q : History}
  {a c : Layer} {f : Rewards} {j : Bool}
variable {a' c' : Layer} {i k l : ℤ} {s t m n y : ℝ} {J : Set ℤ}

variable {z' : Centre} {u : ℝ} {w : History}

lemma Original.prefix_suffix (o : Original v N r B W C z X f j m p)
    (hx : Cutting X) (hr : Room N r z)
    {i' k' : ℤ} {d e : ℝ}
    (ha : IsLayer none a) (hc : IsLayer none c)
    (hi : InBox r W z (time a) i) (hk : InBox r W z (time c) k)
    (hs : (f j).1 i' = ↑s) (ht : (f j).2 k' = ↑t)
    (hu : Ride v X (before 0) a i' i d q) (hw : Ride v X c (after N) k k' e w) :
    s + t + d + e + v*N ≤ m + 4*(C*B) := by
  obtain ⟨hl,hr',s',t',hs',ht',hd⟩ := o.outer hx hr
  obtain ⟨_,he,_⟩ := link_ride (o.mid.2 _ ha _ hi).2 (replay_refl X)
  obtain ⟨_,hf,_⟩ := link_ride (o.mid.2 _ hc _ hk).1 (replay_refl X)
  have hu' := charge_upper o.top hs ht' ((hu.join he hx).join hr' hx)
  have hw' := charge_upper o.top hs' ht ((hl.join hf hx).join hw hx)
  linarith only [hd,hu',hw']

def Core (z : Centre) (b W : ℝ) (Y : AxisZ) (q : History) :=
  q.Valid Y none ∧ before z.1 ≤ q.first ∧ q.last ≤ after (z.1+b) ∧
  q.start ∈ siteWindow z.2 (W+1) ∧ q.finish ∈ siteWindow z.2 (W+1)

/-- Only the first and last new decisions used need to be located. -/
lemma Original.outer_bound (o : Original v N r B W C z X f j m p)
    (g : Good v r B W C z b L h X Y) (hr : Room N r z)
    (hn : Maximum (whole N Y) (price f j) ↑n)
    (hq : Contender (whole N Y) (price f j) s q) (hu : s < n-m) :
    ∃ a c, IsLayer none a ∧ IsLayer none c ∧ q.Within a c ∧
      Core z b W Y (q.restrict a c) ∧
      n - m - s - 4*(C*B) ≤ (q.restrict a c).centered v := by
  obtain ⟨hq',α,β,hα,hβ,hd⟩ := charge_of_contender hn hq v
  rcases exc_decompose g.cutNew g.mono g.extra hq'.1 with hx|hh
  · have hh := charge_upper o.top hα hβ
      (show Ride v X (before 0) (after N) q.start q.finish (q.centered v) q from
        ⟨⟨hx,hq'.2⟩,rfl,rfl,le_rfl⟩)
    linarith only [hu,hh,hd]
  obtain ⟨a,c,ha,hc,hw,hl,hr',hi,hk,hx,hx'⟩ := hh
  obtain ⟨hl',hr'',he⟩ := whole_split g.cutNew hq' ha hc hw v
  obtain ⟨hw',hi',hk'⟩ := splice_restrict g.cutNew hq'.1 ha hc hw
  have hlow : z.1 ≤ time a := Interior.time_mono hl
  have hhigh : time c ≤ z.1+b := Interior.time_mono hr'
  have hac := Interior.time_mono hw.2.1
  have hu' := o.prefix_suffix g.cutOld hr ha hc
    (g.place hr.pos ⟨hlow,hac.trans hhigh⟩ hi) (g.place hr.pos ⟨hlow.trans hac,hhigh⟩ hk)
    hα hβ (q := pre q a) (w := post q c)
    ⟨⟨hx,hl'.path.2⟩,hl'.start,hl'.finish,hl'.gain⟩
    ⟨⟨hx',hr''.path.2⟩,hr''.start,hr''.finish,hr''.gain⟩
  exact ⟨a,c,ha,hc,hw,⟨hw'.1,hl,hr',hi'.symm ▸ hi,hk'.symm ▸ hk⟩,
    by linarith only [hu',hd,he]⟩

end TetrominoDeposition.Shells.Count
