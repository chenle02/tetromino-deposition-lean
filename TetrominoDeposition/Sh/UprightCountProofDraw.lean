/-
Le Chen. T:sh-order, I11d. P:sh-bar-count, A4. The insertion rules provide a draw on each
fixed clock model. Adapted from Shells.Count.{Draw,SourceRaised,SourceAt,SourceProof}. Book,
Chapter 20.
-/
module

public import TetrominoDeposition.Sh.UprightCountProofOriginal
public import TetrominoDeposition.Shells.Count.SourceDensity
public import TetrominoDeposition.Shells.Interior.SepWidth
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology Classical

namespace TetrominoDeposition.Sh.Upright.Counting

open Shells
open Cell (AxisZ Tag)
open Shells.Count (Face Rewards whole Narrow Early InBox Centre Packed Exterior Tests
  MeasurableFace MeasurableRewards tally Moment)

section

open Insertion (Seeds uniforms)

universe u

variable {Ω : Type u} [MeasurableSpace Ω]

/-- The output and seed refer to just one member of the family.
The probability over seeds is a statement on original samples. -/
structure Draw (P : Measure Ω) (f : Ω → AxisZ) (μ : Measure AxisZ)
    (v r B W C ξ K : ℝ) (z : Centre) where
  G : Set AxisZ
  H : Set AxisZ
  out : AxisZ × Seeds Unit → AxisZ
  meas : MeasurableSet G
  inside : (Common.box z.1 z.2 r W).Local (fun X => X ∈ G)
  prob : 1-ξ ≤ μ.real G
  target : MeasurableSet H
  action : Measurable out
  density : ∀ (Y : Type u) [MeasurableSpace Y] (ν : Measure Y) [IsProbabilityMeasure ν],
    ∀ g : AxisZ × Y → ℝ≥0∞, Measurable g →
      (∫⁻ w, g (Prod.map out id w) ∂(μ.prod (uniforms Unit)).prod ν) ≤
        ENNReal.ofReal K * ∫⁻ w, g w ∂μ.prod ν
  chance : ∀ᵐ w ∂P, f w ∈ G → 1/2 ≤ (uniforms Unit).real {s | out (f w,s) ∈ H}
  effect : ∀ᵐ w ∂P.prod (uniforms Unit), out (f w.1,w.2) ∈ H →
    ∃ b L h, L ≤ K*B ∧ Good v r B W C z b L h (f w.1) (out (f w.1,w.2))

end

section

open Common (source single plant)
open Insertion (Code Request Reader Correct Added update)

lemma source_raised {read : Reader} {q : Request} {z : Centre}
    {X : AxisZ} {d : Unit → Code} {b W : ℝ}
    (hc : ∀ Z, RegularAxis Z → Cutting Z) (hb : q.band.span = b)
    (hs : (q.band.sites : Set ℤ) = siteWindow z.2 W)
    (he : Correct read (single q) (source z.1) Finset.univ X d) :
    Raised z b W X (update (source z.1) Finset.univ X d) := by
  obtain ⟨hx,hy,_,_,hf,ha,hl,_⟩ := he
  refine ⟨hx,hy,hc _ hx,hc _ hy,?_,fun t w h => (hl t w).mpr (.inl h),?_⟩
  · have eq : update (source z.1) Finset.univ X d = plant z.1 (d ()) X := by
      exact congrArg (update (source z.1) Finset.univ X)
        (show d = fun _ : Unit => d () from funext fun i => by cases i; rfl)
    rw [eq]
    apply replay_plant hc hx (hf ()).1
    intro t w hw
    have hh := ha () (Finset.mem_univ _) t w hw
    exact ⟨hh.1,hh.2.2.1⟩
  · intro t w hnew hold
    obtain ⟨i,hi,hw⟩ := ((hl t w).mp hnew).resolve_left hold
    have hp := (ha i hi t w hw).2.1
    change t ∈ Ioo z.1 (z.1+q.band.span) ∧ w.1-0 ∈ q.band.sites at hp
    rw [hb,sub_zero] at hp
    rw [← hs]
    exact hp

end

section

open Common (source single)
open Insertion (Reader Request Rule uniforms changed)

lemma source_at {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {f : Ω → AxisZ}
    {μ : Measure AxisZ} [IsProbabilityMeasure μ] {read : Reader} {k : Request → Rule}
    {v r B W C ξ K b L h : ℝ} {z : Centre}
    (ho : Insertion.Original P f μ) (hc : ∀ X, RegularAxis X → Cutting X)
    (hB : 0 < B) (hW : 2 ≤ W) (hC : 10 ≤ C) (hK : 1 ≤ K)
    (hb : b ≤ r/2) (hL : L ≤ K*B) (hh : 2*(100*C)*B ≤ h) (hu : h ≤ L)
    (hd : Addition.Change P f μ read k v r B W (100*C) ξ K z.1 z.2 b L h) :
    Nonempty (Draw P f μ v r B W C ξ K z) := by
  obtain ⟨q,G,H,hs,hw,_,hm,_,hf,hG,hi,hp,hH,_,hchance⟩ := hd
  obtain ⟨hl,hcorrect⟩ := hf.2 (source z.1) Finset.univ
    (fun i _ j _ hn => (hn (Subsingleton.elim i j)).elim)
  let out := changed read k (single q) (source z.1) Finset.univ
  have hact : Measurable out :=
    (hf.1.2.2.1 Finset.univ).2.comp (measurable_prodMk_left (x := source z.1))
  refine ⟨⟨G,H,out,hG,hi,hp,hH.1,hact,Count.source_density hK hm hl,hchance,?_⟩⟩
  have : IsProbabilityMeasure (uniforms Unit) := by unfold uniforms; infer_instance
  filter_upwards [hcorrect,Measure.quasiMeasurePreserving_fst.ae (ho.quiet (z.1-2*r))]
    with w hw' hq hpass
  have hr : Raised z b W (f w.1) (out (f w.1,w.2)) := source_raised hc hs hw hw'
  exact ⟨b,L,h,hL,hr,hB,hW,hC,hb,hh,hu,(hH.2 _ hr.new).mp hpass,hq⟩

end

section

open Variables (Scales)

open Graphical (Counts Clocks)

universe u

abbrev record {Ω : Type u} (N : Ω → Counts) := Cell.stored N (fun _ => full)

abbrev paired {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) (N : Ω → Counts) :=
  (P.map (record N)).prod (P.map (record N))

lemma source_draw {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N : Ω → Counts} [IsProbabilityMeasure (paired P N)] {read : Insertion.Reader}
    {S : Scales} {v : ℝ → ℝ} {C ξ : ℝ}
    (hcl : Clocks P N)
    (ho : Insertion.Original (P.prod P) (Prod.map (record N) (record N)) (paired P N))
    (hc : ∀ X, RegularAxis X → Cutting X)
    (hs : S.Physical v) (hker : Addition.Kernels.{u} read)
    (hshare : Addition.Shared.{u} read S (v 0))
    (hC : 10 ≤ C) (hξ : 0 < ξ) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ᶠ r : ℝ in atTop, 0 < r ∧ 2 ≤ S.W r ∧
      ∀ z, Nonempty (Draw (P.prod P) (Prod.map (record N) (record N))
        (paired P N) (v 0) r (S.B r) (S.W r) C ξ K z) := by
  obtain ⟨k,hk⟩ := hker Ω P N hcl
  obtain ⟨K,hK,he⟩ := hshare (100*C) ξ (by linarith) hξ
  refine ⟨K,hK,?_⟩
  filter_upwards [he,eventually_gt_atTop 0,
    Interior.sep_width hs (show (0:ℝ) < 2⁻¹ by norm_num)] with r he' hr hw
  have hW : 2 ≤ S.W r := by linarith only [hw]
  obtain ⟨b,L,_,hb,hL,hz⟩ := he'
  refine ⟨hr,hW,fun z => ?_⟩
  obtain ⟨h,hh,hl,hd⟩ := hz z.1 z.2
  exact source_at ho hc (hs.pos r hr) hW hC hK hb hL hh hl (hd Ω P N hcl k hk)

end

end TetrominoDeposition.Sh.Upright.Counting
