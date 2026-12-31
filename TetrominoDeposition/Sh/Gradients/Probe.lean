/-
Le Chen. I12c. A rational probe in the same unit bin, including its left endpoint. Book,
Chapter 20. Adapted from Exchange.Weights.counted_of_paths, adding the exact integer case.
-/
module

public import TetrominoDeposition.Sh.Gradients.Tickets
public import TetrominoDeposition.Exchange.WitnessPaths

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Set Filter
open scoped NNReal Classical Topology

namespace TetrominoDeposition.Sh.Upright.Cuts.Gradient

open Graphical (Counts Time good Clocks)
open Shells
open Shells.Variables (Scales)
open Anchor (pre post Span)
open Witness (Datum)

universe u

variable {n : Counts} {a b c : Layer} {i j x y : ℤ} {d : Data} {S : Scales}
  {p q : History} {H t : Time} {v K R L : ℝ}

open Exchange.Weights (layer_mono)

lemma same_bin {X : Cell.AxisZ} (hp : p.Valid X none) (hq : q.Valid X none)
    {t T : ℝ} (ht : 0 < t) :
    ∃ u : ℚ, (⌊t⌋:ℝ) ≤ (u:ℝ) ∧ (u:ℝ) ≤ t ∧ 0 < (u:ℝ) ∧
      p.site (before (-(T-u))) = p.site (before (-(T-t))) ∧
      q.site (before (-(T-u))) = q.site (before (-(T-t))) := by
  rcases (Int.floor_le t).eq_or_lt with he|hl
  · exact ⟨⌊t⌋,by simpa only [Rat.cast_intCast,he] using
      (show t ≤ t ∧ t ≤ t ∧ 0 < t ∧ p.site (before (-(T-t))) = p.site (before (-(T-t))) ∧
        q.site (before (-(T-t))) = q.site (before (-(T-t))) from ⟨le_rfl,le_rfl,ht,rfl,rfl⟩)⟩
  obtain ⟨v,hv,hg⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp
    ((Exchange.site_left hp (-(T-t))).and (Exchange.site_left hq (-(T-t))))
  have hv' : v < -(T-t) := hv
  obtain ⟨u,hu,hu'⟩ := exists_rat_btwn (show max (⌊t⌋:ℝ) (v+T) < t from
    max_lt hl (by linarith))
  obtain ⟨h₁,h₂⟩ := max_lt_iff.mp hu
  have h₀ : (0:ℝ) ≤ ⌊t⌋ := by exact_mod_cast Int.floor_nonneg.mpr ht.le
  exact ⟨u,h₁.le,hu'.le,h₀.trans_lt h₁,hg
    (show -(T-(u:ℝ)) ∈ Ioo v (-(T-t)) from ⟨by linarith,by linarith⟩)⟩

lemma shorter {X : Cell.AxisZ} (hp : p.Across X none a b) (hq : q.Across X none a b)
    {e : Layer} (ha : IsLayer none a) (hc : IsLayer none c) (he : IsLayer none e)
    (h₁ : a ≤ c) (h₂ : c ≤ e) (h₃ : e ≤ b)
    (hd : (p.restrict a e).Apart (q.restrict a e) none) :
    (p.restrict a c).Apart (q.restrict a c) none := by
  have part {g : History} (hg : g.Across X none a b)
      {m : Layer} (hm : IsLayer none m) (m1 : a ≤ m) (m2 : m ≤ b) :=
    (CuttingPlanarity.cutting X).1 g none hg.1 a m ha hm
      ⟨hg.2.1.le,m1,m2.trans hg.2.2.ge⟩
  obtain ⟨p1,p2⟩ := part hp hc h₁ (h₂.trans h₃)
  obtain ⟨_,q2⟩ := part hq hc h₁ (h₂.trans h₃)
  obtain ⟨p3,p4⟩ := part hp he (h₁.trans h₂) h₃
  obtain ⟨q3,q4⟩ := part hq he (h₁.trans h₂) h₃
  rintro r ⟨⟨r0,r1,r2⟩,_,r5⟩
  have hr : r ∈ Icc a c := ⟨p1.2.1.ge.trans r1,r2.trans p1.2.2.le⟩
  have hr' : r ∈ Icc a e := ⟨hr.1,hr.2.trans h₂⟩
  refine hd r ⟨⟨r0,p3.2.1.le.trans hr'.1,hr'.2.trans p3.2.2.ge⟩,
    ⟨r0,q3.2.1.le.trans hr'.1,hr'.2.trans q3.2.2.ge⟩,?_⟩
  exact (p4 r hr').trans ((p2 r hr).symm.trans (r5.trans ((q2 r hr).trans (q4 r hr').symm)))

lemma counted (U : UprightPaths.{u}) {w : Datum} (hn : w.Quiet)
    (hp : w.Through true L p) (hq : w.Through false L q)
    (hd : (p.restrict (pre w.H) (pre w.r)).Apart (q.restrict (pre w.H) (pre w.r)) none)
    {D : ℝ} (hL : 4*L ≤ Real.log (2+(w.H:ℝ))^D) (hl : 1 ≤ L) :
    Bar.countedAt w.m w.H w.H (uprightOffers w.list) D ⌊w.o.1⌋ w.o.2 := by
  obtain ⟨h₀,h₁⟩ := hn.2.1
  obtain ⟨k,hk,hj,ha,hb⟩ := tickets U hn.1 hp hq
  have h := axis_path hp.1.1
  have h' := axis_path hq.1.1
  obtain ⟨u,hu,ht,ht',hp',hq'⟩ := same_bin (T := (w.H:ℝ)) h.1 h'.1 h₀
  have hr : pre w.r = before (-((w.H:ℝ)-w.o.1)) := by
    rw [pre,Datum.r,Real.coe_toNNReal _ (by linarith)]
  have hx := hp.2.1
  have hy := hq.2.1
  rw [hr] at hx hy hd
  refine ⟨u,hu,ht.trans_lt (Int.lt_floor_add_one _),ht',ht.trans_lt h₁,k,p,q,w.o.2+1,
    h,h',hk,hj,hp'.trans hx,hq'.trans hy,?_,?_,ha.trans hL,hb.trans hL⟩
  · have he : |(w.o.2:ℝ)-((w.o.2+1:ℤ):ℝ)| = 1 := by push_cast; norm_num
    rw [he]; exact le_trans (by linarith only [hl]) hL
  exact shorter h h' (.inl rfl) (.inl rfl) (.inl rfl)
    (layer_mono (by linarith)) (layer_mono (by linarith)) (layer_mono (by linarith)) hd

end TetrominoDeposition.Sh.Upright.Cuts.Gradient
