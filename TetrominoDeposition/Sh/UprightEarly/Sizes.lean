/- Le Chen. I12b. Pad by stationary paths to read all sites and all subintervals. -/
module

public import TetrominoDeposition.Sh.UprightEarly.ReadMax

@[expose] public section
noncomputable section

open Set Filter MeasureTheory
open scoped NNReal Classical

namespace TetrominoDeposition.Sh.Upright.Cuts

open Graphical Shells
open Anchor (axis pre post Span layer)
open Shells.Variables (Scales)

universe u

open Diameter

lemma sizeVersions (P : UprightPaths.{u}) (d : Data) :
    ∃ K J : Counts → ℝ, Measurable K ∧ Measurable J ∧
      ∀ m, good m → d.Sizes m (K m) (J m) := by
  let R := pre d.H
  let L := pre 0
  let U := post 0
  obtain ⟨K,hK,hk⟩ := readMax R L (fun _ => {i | d.starts i}) (fun _ => test_const _)
    (fun p => p.finish.natAbs) fun i =>
      (measurable_of_countable Int.natAbs).comp ((read_finish _ _ i).comp axis_meas)
  obtain ⟨J,hJ,hj⟩ := readMax R U (fun m => {i | |(i : ℝ)| ≤ K m + 5})
    (fun _ => measurableSet_le measurable_const (hK.add_const _)) (fun p => p.steps.length)
    (fun i => by simp only [readHistory,List.length_map]; exact measurable_const)
  refine ⟨K,J,hK,hJ,?_⟩
  intro m hm
  have hx := axis_regular hm.1
  have hc := (P.geometry.2 _ hm).1
  have h₁ := whole d
  have h₂ := fullSpan d
  obtain ⟨s,⟨hs,hs',_⟩,_⟩ := Variables.stay hx h₁.1 h₁.2.1 h₁.2.2.1 d.list.j 0
  have hreach := hk m hm (domain_finite P hm h₁ (starts_finite d)) ⟨s,hs,.inl hs'⟩
  have hn : 0 ≤ K m := (Nat.cast_nonneg s.finish.natAbs).trans
    (hreach.2 ⟨s,⟨hs,.inl hs'⟩,rfl⟩)
  obtain ⟨z,⟨hz,hz',_⟩,_⟩ := Variables.stay hx h₂.1 h₂.2.1 h₂.2.2.1 0 0
  have hlen := hj m hm (domain_finite P hm h₂ (box_finite _))
    ⟨z,hz,show |(z.start : ℝ)| ≤ K m + 5 from by rw [hz',Int.cast_zero,abs_zero]; linarith⟩
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩
  · obtain ⟨p,⟨hp,hi⟩,he⟩ := hreach.1
    refine ⟨p,hp,hi,p.last,⟨hp.1.2.1,hp.1.2.2.1,le_rfl⟩,?_⟩
    rw [← he]
    change (p.finish.natAbs : ℝ) = |(p.finish : ℝ)|
    rw [Nat.cast_natAbs,Int.cast_abs]
  · rintro _ ⟨p,hp,hi,c,hc',rfl⟩
    obtain ⟨hp',he,hf⟩ := splice_restrict hc hp.1 hp.1.1 hc'.1
      ⟨le_rfl,hc'.2.1,hc'.2.2⟩
    have hp'' : (p.restrict p.first c).Across (axis m) none (pre d.H) c := ⟨hp'.1,hp.2.1,rfl⟩
    obtain ⟨q,⟨hq,he',hf'⟩,_⟩ := Variables.stay hx hc'.1 h₁.2.1
      (hc'.2.2.trans_eq hp.2.2) (p.site c) 0
    have hr := splice_two hc hp'' hq (hf.trans he'.symm)
    have hstart : d.starts ((p.restrict p.first c).join q).start := by
      change d.starts (p.restrict p.first c).start
      rw [he,← splice_start hc hp.1]
      exact hi
    have hbound := hreach.2 ⟨_,⟨hr.1,hstart⟩,rfl⟩
    simpa only [hr.2,hf',Nat.cast_natAbs,Int.cast_abs] using hbound
  · obtain ⟨p,⟨hp,hi⟩,he⟩ := hlen.1
    refine ⟨_,_,h₂,le_rfl,le_rfl,p,hp,hi,?_⟩
    rw [(((P.geometry.2 _ hm).2 _ _ h₂).2.2 p hp).1]
    exact he.symm
  · rintro _ ⟨a,b,hab,ha,hb,p,hp,hi,rfl⟩
    obtain ⟨q,⟨hq,he,hf⟩,_⟩ := Variables.stay hx h₂.1 hab.1 ha p.start 0
    obtain ⟨r,⟨hr,he',_⟩,_⟩ := Variables.stay hx hab.2.1 h₂.2.1 hb p.finish 0
    obtain ⟨ht,hf'⟩ := splice_two hc hq hp hf
    have hw := (splice_two hc ht hr (hf'.trans he'.symm)).1
    have hs' : |(q.start : ℝ)| ≤ K m + 5 := he.symm ▸ hi
    refine le_trans ?_ (hlen.2 ⟨_,⟨hw,hs'⟩,rfl⟩)
    rw [(((P.geometry.2 _ hm).2 _ _ hab).2.2 p hp).1]
    simp only [History.join,List.length_append]
    exact Nat.cast_le.mpr (by omega)

end TetrominoDeposition.Sh.Upright.Cuts
