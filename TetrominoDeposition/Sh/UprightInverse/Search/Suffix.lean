/-
Le Chen. I9c. Move the earlier penalty to the end of the horizon. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.UprightInverse.Search.Bounds
public import TetrominoDeposition.Sh.UprightInverse.Search.SlabRead
public import TetrominoDeposition.Sh.AnchorLawsProof

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set
namespace TetrominoDeposition.Sh.Upright.Inverse.Search
open Graphical

def shortExcess (n : Counts) (s : Time) (J : Set ℤ) (v B z : ℝ) : Prop :=
  ∃ y ∈ J, ∃ (x : ℤ) (q : ℝ), best (3/4) n full 0 s x y = ↑q ∧
    z * B < q - (s : ℝ) * v + |(x : ℝ) - y| / (2 * B)

private lemma short_iff {n : Counts} (hn : good n) (s : Time) (J : Set ℤ)
    (v B z : ℝ) :
    shortExcess n s J v B z ↔ n ∈ (endpointEvent s J (fun x y =>
      z*B + (s:ℝ)*v - |(x : ℝ) - y| / (2*B)))ᶜ := by
  rw [mem_compl_iff, endpointEvent_iff hn]
  unfold endpointBound
  push Not
  exact exists_congr fun _ => and_congr_right fun _ => exists_congr fun _ =>
    exists_congr fun _ => and_congr_right fun _ => by constructor <;> intro h <;> linarith only [h]

/-- The fixed upper tail ranges over all earlier cuts at time T. To bound
an age s ≤ T at scale B(T), translate the whole interval to (T-s,T].
Only the countable endpoint reader crosses the equality of laws. -/
lemma shortExcess_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {N : Ω → Counts} {v C c t₀ z : ℝ} {b : ℝ → ℝ}
    {s T : Time} {J : Set ℤ} (hcl : Clocks P N)
    (h : TailBounds P N v b C c t₀) (hT : t₀ ≤ (T:ℝ)) (hs : s ≤ T) (hz : 1 ≤ z)
    (hdiam : ∀ i ∈ J, ∀ j ∈ J, |(i:ℝ)-j| ≤ 2 * (b T)^2) :
    P.real {ω | shortExcess (N ω) s J v (b T) z} ≤ C * Real.exp (-(c*z)) := by
  obtain ⟨a,ha'⟩ := exists_add_of_le hs
  have ha : T = a+s := ha'.trans (add_comm s a)
  let R := fun x y : ℤ => z*b T + (s:ℝ)*v - |(x : ℝ) - y| / (2*b T)
  let S := (endpointEvent s J R)ᶜ
  have hd := (Cell.uncolour_law (Cell.cell_inputs (Sh.Anchor.full_marked hcl)) a).2
  have he : P.real {ω | shortExcess (N ω) s J v (b T) z} = P.real (N ⁻¹' S) := by
    apply measureReal_congr
    filter_upwards [Cell.search_event hcl] with ω hω
    exact short_iff hω.1 s J v (b T) z
  rw [he, show P.real (N ⁻¹' S) = P.real ((Cell.elapsed a ∘ N) ⁻¹' S) from
    congrArg ENNReal.toReal (hd.measure_mem_eq (endpointEvent_meas s J R).compl).symm]
  refine le_trans ?_ ((h T hT z hz).1 J hdiam)
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  apply measure_mono_ae
  filter_upwards [Cell.search_event hcl] with ω hω hbad
  obtain ⟨y,hy,x,q,hq,hf⟩ :=
    (short_iff (Cell.elapsed_good hω.1 a) s J v (b T) z).mpr hbad
  rw [best_after hω.1, ← ha] at hq
  refine ⟨a,le_trans le_self_add ha.ge,y,hy,x,q,hq,?_⟩
  simpa only [ha, NNReal.coe_add, add_sub_cancel_left] using hf

end TetrominoDeposition.Sh.Upright.Inverse.Search
