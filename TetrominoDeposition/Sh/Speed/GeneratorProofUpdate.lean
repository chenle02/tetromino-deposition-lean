/-
T:sh-order K2b2. Local evolution on the enlarged anchor set. Adapted from the project's
Cell/SingleArrival, ReadWindow and PatternUpdate. Book, Chapter 14. Physical time on the line.
-/
module

public import TetrominoDeposition.Sh.Speed.GeneratorProofPatterns

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Sh.Speed.GeneratorProof
open Graphical Cell

variable {n : Counts} {b : Marks} {s t : Time} {A K : Finset ℤ}
  {p : ℤ × Mark} {i j c : ℤ} {g : Mark}

/-- A writer at i has anchor in [i−3,i]. A column read by that
writer can itself have writers as far out as i−7 and i+4. -/
def region (A : Finset ℤ) := A.biUnion fun i => Finset.Icc (i - 7) (i + 4)

lemma writer (hi : i ∈ A) (hit : i - j ∈ footprint g) : j ∈ anchors A := by
  have := Finset.mem_Icc.mp (footprint_range _ _ hit)
  exact Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_Icc.mpr (by omega)⟩

lemma anchors_sub (A : Finset ℤ) : anchors A ⊆ region A := by
  intro j hj
  obtain ⟨i, hi, h⟩ := Finset.mem_biUnion.mp hj
  have := Finset.mem_Icc.mp h
  exact Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_Icc.mpr (by omega)⟩

lemma reader_writer {a : ℤ} {g' : Mark} (hi : i ∈ A) (hit : i - a ∈ footprint g)
    (read : c ∈ readers g) (old : a + c - j ∈ footprint g') : j ∈ region A := by
  have hx := Finset.mem_Icc.mp (footprint_range _ _ hit)
  have hy := Finset.mem_Icc.mp (readers_range read)
  have hz := Finset.mem_Icc.mp (footprint_range _ _ old)
  exact Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_Icc.mpr (by omega)⟩

/-- In the one-launch case every ring in the region is exactly the
specified arrival, with its full catalogue mark. -/
lemma only_fire {v : Time} (hn : regular n) (hs : (n,b) ∈ single K t p)
    (hj : j ∈ K) (hv : v ≤ t) (hf : fires n b j v g) :
    j = p.1 ∧ v = arrival n p.1 t 0 ∧ g = p.2 := by
  obtain ⟨k, hk, he, hm⟩ := (fires_iff_index hn b hv g).mp hf
  have hc : n j t = spikeCount p.1 j := pattern_iff.mp hs.1 j hj
  have h : p.1 = j := by
    by_contra h
    simp [spikeCount,h] at hc
    omega
  subst j
  simp [spikeCount] at hc
  have hk0 : k = 0 := by omega
  subst k
  exact ⟨rfl, he.symm, hm.symm.trans hs.2⟩

lemma flow_single (hn : regular n) (hi : i ∈ A) (hs : (n,b) ∈ single (region A) t p)
    (f : Profile ℝ) (u : ℝ) :
    flow realStep n b 0 (withSlope u f) t i =
      withSlope u (launch u p f) i := by
  by_cases hit : i - p.1 ∈ footprint p.2
  · let v := arrival n p.1 t 0
    have ht : v ≤ t := arrival_horizon _ _ _ _
    have hc : n p.1 t = 1 := by
      have e : n p.1 t = spikeCount p.1 p.1 :=
        pattern_iff.mp hs.1 p.1 (anchors_sub A (writer hi hit))
      simpa [spikeCount] using e
    have hf := (fires_iff_index (a:=p.1) hn b ht p.2).mpr ⟨0, by omega, rfl, hs.2⟩
    have last : Last n b i (Ioc 0 t) v p.1 p.2 := by
      refine ⟨⟨hf.1.1, ht⟩, hf, hit, ?_⟩
      rintro w hw ⟨j, g, fire, write⟩
      exact (only_fire hn hs (anchors_sub A (writer hi write)) hw.2 fire).2.1.le
    have prior (c) (read : c ∈ readers p.2) :
        Answer realStep n b 0 (withSlope u f) (p.1+c) (Ioo 0 v)
          (withSlope u f (p.1+c)) := by
      apply Answer.leaf
      rintro w hw ⟨j, g, fire, write⟩
      have hj := reader_writer hi hit read write
      exact hw.2.ne (only_fire hn hs hj (hw.2.le.trans ht) fire).2.1
    have e := (Answer.node last (fun c => withSlope u f (p.1+c)) prior).flow_eq reads_real hn
    simpa only [withSlope, launch, ite_eq_left hit, sub_add_cancel] using e
  · have clear : ∀ w ∈ Ioc 0 t, ¬ cover n b i w := by
      rintro w hw ⟨j, g, fire, write⟩
      obtain ⟨hj, _, hg⟩ := only_fire hn hs (anchors_sub A (writer hi write)) hw.2 fire
      exact hit (by rw [hj, hg] at write; exact write)
    have e : flow realStep n b 0 (withSlope u f) t i = withSlope u f i :=
      (Answer.leaf clear).flow_eq reads_real hn
    simpa only [withSlope, launch, ite_eq_right hit] using e

lemma resume_flow (hn : good n) (b : Marks) (s t : Time) (f : Profile ℝ) :
    flow realStep n b s f (s+t) =
      flow realStep (elapsed s n) (resumeAt s (n,b)).2 0 f t := by
  funext i
  have he : routes (elapsed s n) (resumeAt s (n,b)).2 0 t i =
      routes n b s (s+t) i := by
    ext ⟨cs,x,q⟩
    have he := (resume_routes hn s b).2 (initialWindow t) i cs x q
    simp only [initialWindow,add_zero] at he
    exact he
  have l := profile_max (b:=b) (s:=s) (t:=s+t) (y:=i) hn f
  have r := profile_max (b:=(resumeAt s (n,b)).2) (s:=0) (t:=t) (y:=i) (elapsed_good hn s) f
  rw [he] at r
  exact l.unique r

def field (n : Counts) (b : Marks) (u : ℝ) (s : Time) (i : ℤ) :=
  lineScore n b i (initialWindow s) .output u

lemma restore_height (hn : good n) (b : Marks) (u : ℝ) (s : Time) :
    withSlope u (field n b u s) =
      flow realStep n b 0 (fun i => u * i) s := by
  funext i
  simp only [withSlope,field,← affine_height hn,sub_add_cancel]

lemma restart (hn : good n) (b : Marks) (u : ℝ) (s t : Time) :
    withSlope u (field n b u (s+t)) =
      flow realStep (elapsed s n) (resumeAt s (n,b)).2 0
        (withSlope u (field n b u s)) t := by
  rw [restore_height hn,restore_height hn,← resume_flow hn,
    (flow_evolves reads_real hn b).2.1 0 s (s+t) bot_le le_self_add]

lemma no_change (hn : good n) (hq : resumeAt s (n,b) ∈ quietSet (region A) t)
    (u : ℝ) : EqOn (field n b u (s+t)) (field n b u s) (A : Set ℤ) := by
  intro i hi
  have he := congrFun (restart hn b u s t) i
  have clear : ∀ w ∈ Ioc 0 t, ¬ cover (elapsed s n) (resumeAt s (n,b)).2 i w := by
    rintro w hw ⟨j, g, fire, write⟩
    have hz : elapsed s n j t = 0 := pattern_iff.mp hq j (anchors_sub A (writer hi write))
    exact (ring_pos_count (elapsed_regular hn.1 s) fire.1 hw.2).ne' hz
  have eq : flow realStep (elapsed s n) (resumeAt s (n,b)).2 0 (withSlope u (field n b u s)) t i =
      withSlope u (field n b u s) i :=
    (Answer.leaf clear).flow_eq reads_real (elapsed_regular hn.1 s)
  exact add_right_cancel (show field n b u (s+t) i + u * i =
    field n b u s i + u * i from he.trans eq)

lemma one_change (hn : good n) (hs : resumeAt s (n,b) ∈ single (region A) t p)
    (u : ℝ) : EqOn (field n b u (s+t)) (launch u p (field n b u s)) (A : Set ℤ) := by
  intro i hi
  have he := congrFun (restart hn b u s t) i
  have eq := flow_single (b:=(resumeAt s (n,b)).2) (elapsed_regular hn.1 s)
    (show i ∈ A from hi) hs (field n b u s) u
  exact add_right_cancel (show field n b u (s+t) i + u * i =
    launch u p (field n b u s) i + u * i from he.trans eq)

end TetrominoDeposition.Sh.Speed.GeneratorProof
