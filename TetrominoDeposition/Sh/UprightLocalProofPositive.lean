/-
Le Chen. T:sh-order, I10f. Positive cylinder events for a finite family of clocks. Book,
Chapters 16 and 20.
-/
module

public import TetrominoDeposition.Sh.UprightLocalTarget
public import TetrominoDeposition.Graphical.Regular

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped NNReal Classical

namespace TetrominoDeposition.Sh.Upright.LocalBox

open Graphical Shells
open Anchor (Span axis pre post)

open ProbabilityTheory

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {N : Ω → Counts}

lemma inc_pos (hn : Clocks P N) (i : ℤ) {s t : Time} (h : s < t) (k : ℕ) :
    0 < P {ω | N ω i t - N ω i s = k} := by
  rw [(hn.2.2.2.2 i s t h.le).measure_eq (p := fun l => l = k)
    (to_countable _).measurableSet]
  change 0 < poissonMeasure (t-s) {k}
  rw [poissonMeasure_singleton]
  have hr := tsub_pos_of_lt h
  positivity

lemma all_pos {ι 𝓧 : Type*} [MeasurableSpace 𝓧] {X : ι → Ω → 𝓧}
    (hi : iIndepFun X P) {S : Set ι} (hs : S.Finite)
    {B : ι → Set 𝓧} (hm : ∀ i, MeasurableSet (B i))
    (hp : ∀ i ∈ S, 0 < P (X i ⁻¹' B i)) :
    0 < P {ω | ∀ i ∈ S, X i ω ∈ B i} := by
  have he : {ω | ∀ i ∈ S, X i ω ∈ B i} = ⋂ i ∈ hs.toFinset, X i ⁻¹' B i := by
    ext ω
    simp
  rw [he,hi.measure_inter_preimage_eq_mul hs.toFinset (sets := B) (fun i _ => hm i)]
  exact pos_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i h => (hp i (hs.mem_toFinset.mp h)).ne')

def one (l u T : Time) : Set (Time → ℕ) :=
  {x | x l = 0 ∧ x u = 1 ∧ x T = 1}

lemma one_meas (l u T : Time) : MeasurableSet (one l u T) :=
  (measurableSet_eq_fun (measurable_pi_apply l) measurable_const).inter
    ((measurableSet_eq_fun (measurable_pi_apply u) measurable_const).inter
      (measurableSet_eq_fun (measurable_pi_apply T) measurable_const))

lemma one_pos [IsProbabilityMeasure P] (hn : Clocks P N) (i : ℤ) {l u T : Time} (hl : 0 < l) (hu : l < u) (hT : u < T) :
    0 < P {ω | N ω i ∈ one l u T} := by
  let τ : Fin 4 → Time := ![0,l,u,T]
  have hτ : StrictMono τ := by
    apply Fin.strictMono_iff_lt_succ.mpr
    intro j
    fin_cases j
    · exact hl
    · exact hu
    · exact hT
  let B : Fin 3 → Set ℕ := fun j => {(![0,1,0] : Fin 3 → ℕ) j}
  have hi := hn.2.2.2.1 i 3 τ hτ.monotone
  have hall := all_pos hi (finite_univ : (univ : Set (Fin 3)).Finite)
    (B := B) (fun _ => (to_countable _).measurableSet) (fun j _ =>
      inc_pos hn i (hτ (show j.castSucc < j.succ from Fin.castSucc_lt_succ)) _)
  refine hall.trans_le (measure_mono_ae ?_)
  filter_upwards [regular_ae hn] with ω hω h
  have h₀ : N ω i l - N ω i 0 = 0 := h 0 trivial
  have h₁ : N ω i u - N ω i l = 1 := h 1 trivial
  have h₂ : N ω i T - N ω i u = 0 := h 2 trivial
  have h₃ := (hω i).2.1 hT.le
  rw [(hω i).1] at h₀
  change N ω i l = 0 ∧ N ω i u = 1 ∧ N ω i T = 1
  omega

lemma silent_pos [IsProbabilityMeasure P] (hn : Clocks P N) {T : Time} (hT : 0 < T) (i : ℤ) :
    0 < P {ω | N ω i T = 0} := by
  refine (inc_pos hn i hT 0).trans_le (measure_mono_ae ?_)
  filter_upwards [regular_ae hn] with ω hω h
  simpa only [(hω i).1, Nat.sub_zero] using h

lemma site_meas (hn : Clocks P N) (J : Set ℤ) :
    Measurable (fun ω => siteData J (N ω)) := Measurable.of_eval fun _ => hn.1.eval

lemma separate (hn : Clocks P N) {J K : Set ℤ} (hd : Disjoint J K)
    {A : Set (J → Time → ℕ)} {B : Set (K → Time → ℕ)}
    (ha : MeasurableSet A) (hb : MeasurableSet B)
    (hp : 0 < P {ω | siteData J (N ω) ∈ A}) (hq : 0 < P {ω | siteData K (N ω) ∈ B})
    {E : Ω → Prop} (he : ∀ᵐ ω ∂P, E ω) :
    ∃ ω, E ω ∧ siteData J (N ω) ∈ A ∧ siteData K (N ω) ∈ B := by
  have hi : IndepFun (fun ω => siteData J (N ω)) (fun ω => siteData K (N ω)) P :=
    hn.2.2.1.indepFun_set J K hd (fun i => hn.1.eval)
  have pos : 0 < P {ω | siteData J (N ω) ∈ A ∧ siteData K (N ω) ∈ B} :=
    (pos_iff_ne_zero.mpr (mul_ne_zero hp.ne' hq.ne')).trans_eq (hi.measure_inter_preimage_eq_mul _ _ ha hb).symm
  by_contra! H
  exact pos.ne' (measure_eq_zero_iff_ae_notMem.mpr
    (he.mono fun ω hω h => H ω hω h.1 h.2))

end TetrominoDeposition.Sh.Upright.LocalBox
