/-
Le Chen. Unit A3 AffineCombination: one-`T` construction of the independent
measurable staircase events. Fixed `k` and `C` give strip radius
`C*k^{3/4} + 10` and success probability `p = 1/(2k)`. On a window of sticky
duration `T` with `D(T) ≥ 1`, a mesh with `|ν| Δ ≤ 1` and integer translates
`b` gives independent measurable translate events `trEvent` all with common
probability `p_T`, and slab events `slEvent` with the same probability whose
union contains the `Paths` good event. Each `trEvent i` implies `inStrip` at
centre `b i` almost surely.
-/

module

public import TetrominoDeposition.Speed.AffineCombination.PieceSlab
public import TetrominoDeposition.Speed.AffineCombination.TransGeom

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped Topology
open TetrominoDeposition.Graphical TetrominoDeposition.Cell
open TetrominoDeposition.Ages

namespace TetrominoDeposition.Speed
namespace Rays
namespace A3

def stCuts {Ω : Type*} [MeasurableSpace Ω] (X : Diagram Ω) (dS a_s : ℝ) :
    ℕ → Time := fun m => X.physical a_s + X.physical ((m : ℝ) * dS)

lemma stCuts_step {Ω : Type*} [MeasurableSpace Ω] (X : Diagram Ω)
    {dS a_s : ℝ} (hdS : 0 < dS) (k : ℕ) :
    stCuts X dS a_s (k + 1) = stCuts X dS a_s k + X.physical dS := by
  unfold stCuts
  have harg : (((k + 1 : ℕ) : ℝ) * dS) = (k : ℝ) * dS + dS := by push_cast; ring
  rw [harg, X.physical_add (mul_nonneg (Nat.cast_nonneg k) hdS.le) hdS.le]
  exact (add_assoc (X.physical a_s) (X.physical ((k : ℝ) * dS)) (X.physical dS)).symm

lemma stCuts_mono {Ω : Type*} [MeasurableSpace Ω] (X : Diagram Ω)
    {dS a_s : ℝ} (hdS : 0 < dS) : Monotone (stCuts X dS a_s) := by
  intro a b hab
  simp only [stCuts]
  apply add_le_add (le_refl (X.physical a_s))
  apply physical_mono_r X
  apply mul_le_mul_of_nonneg_right _ hdS.le
  exact_mod_cast hab

lemma stCuts_zero {Ω : Type*} [MeasurableSpace Ω] (X : Diagram Ω)
    (dS a_s : ℝ) : stCuts X dS a_s 0 = X.physical a_s := by
  simp only [stCuts, Nat.cast_zero, zero_mul]
  rw [physical_zero_a3, add_zero]

lemma stCuts_last {Ω : Type*} [MeasurableSpace Ω] (X : Diagram Ω)
    {T : ℝ} {N : ℕ} (hN : 1 ≤ N) (a_s : ℝ) :
    stCuts X (meshD T N) a_s N = X.physical a_s + X.physical T := by
  have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  have he : (N : ℝ) * meshD T N = T := by
    unfold meshD
    field_simp
  simp only [stCuts]
  rw [he]

def trEvent {Ω : Type*} [MeasurableSpace Ω] (X : Diagram Ω)
    (v ν T : ℝ) (N : ℕ) (W loss0 : ℝ) (b : Fin m → ℤ) (i : Fin m) :
    Set Ω :=
  blockFs X (stCuts X (meshD T N) 0) (meshDP X T N)
    (fun j k => b j + relFrozen ν T (meshD T N) k) W N i ⁻¹'
    stairU (meshDP X T N) (relFrozen ν T (meshD T N)) W N
      (stairRewOK X v T loss0 N)

def slEvent {Ω : Type*} [MeasurableSpace Ω] (X : Diagram Ω)
    (v ν T : ℝ) (N : ℕ) (W loss0 : ℝ) (z : ℤ) (a_s : ℝ) : Set Ω :=
  blockFs X (stCuts X (meshD T N) a_s) (meshDP X T N)
    (fun _ k => z + relFrozen ν T (meshD T N) k) W N (0 : ℕ) ⁻¹'
    stairU (meshDP X T N) (relFrozen ν T (meshD T N)) W N
      (stairRewOK X v T loss0 N)

lemma trEvent_meas {Ω : Type*} [MeasurableSpace Ω] (X : Diagram Ω)
    (v ν T : ℝ) (N : ℕ) (W loss0 : ℝ) (b : Fin m → ℤ) (i : Fin m) :
    MeasurableSet (trEvent X v ν T N W loss0 b i) :=
  (blockFs_meas X _ _ _ W N i) (stairU_meas _ _ _ _ _)

lemma slEvent_prob_eq {Ω : Type*} [MeasurableSpace Ω] (X : Diagram Ω)
    (v ν T : ℝ) (_hT : 0 < T) (_hN : 1 ≤ N) (W loss0 : ℝ)
    (z₁ z₂ : ℤ) (a₁ a₂ : ℝ)
    (hoff : ∀ k : Fin N, X.physical ((k.val : ℝ) * meshD T N) +
      X.physical (meshD T N) ≤ X.physical T) :
    X.law.real (slEvent X v ν T N W loss0 z₁ a₁) =
      X.law.real (slEvent X v ν T N W loss0 z₂ a₂) := by
  unfold slEvent
  exact blockFs_prob_const X T
    (fun m => X.physical ((m : ℝ) * meshD T N)) (relFrozen ν T (meshD T N))
    (X.physical (meshD T N)) W N (stairRewOK X v T loss0 N) hoff
    (i₁ := (0 : ℕ)) (i₂ := (0 : ℕ)) (hc₁ := fun k => add_comm _ _)
    (hc₂ := fun k => add_comm _ _)

lemma trEvent_prob_eq_sl {Ω : Type*} [MeasurableSpace Ω] (X : Diagram Ω)
    (v ν T : ℝ) (_hT : 0 < T) (_hN : 1 ≤ N) (W loss0 : ℝ) (b : Fin m → ℤ)
    (i : Fin m) (z₂ : ℤ) (a₂ : ℝ)
    (hoff : ∀ k : Fin N, X.physical ((k.val : ℝ) * meshD T N) +
      X.physical (meshD T N) ≤ X.physical T) :
    X.law.real (trEvent X v ν T N W loss0 b i) =
      X.law.real (slEvent X v ν T N W loss0 z₂ a₂) := by
  unfold trEvent slEvent
  exact blockFs_prob_const X T
    (fun m => X.physical ((m : ℝ) * meshD T N)) (relFrozen ν T (meshD T N))
    (X.physical (meshD T N)) W N (stairRewOK X v T loss0 N) hoff
    (i₁ := i) (i₂ := (0 : ℕ)) (hc₁ := fun k => add_comm _ _)
    (hc₂ := fun k => add_comm _ _)

lemma trEvent_indep {Ω : Type*} [MeasurableSpace Ω] (X : Diagram Ω)
    (v ν T : ℝ) (hT : 0 < T) (hN : 1 ≤ N) (W loss0 : ℝ) (b : Fin m → ℤ)
    (hsep : ∀ i j : Fin m, i ≠ j → ∀ k : Fin N,
      2 * W < |((b i + relFrozen ν T (meshD T N) k.val : ℤ) : ℝ) -
        ((b j + relFrozen ν T (meshD T N) k.val : ℤ) : ℝ)|) :
    iIndepSet (fun i : Fin m => trEvent X v ν T N W loss0 b i) X.law := by
  have hdP : 0 < X.physical (meshD T N) := meshDP_pos X hT hN
  have hstep : ∀ k, stCuts X (meshD T N) 0 (k + 1) =
      stCuts X (meshD T N) 0 k + X.physical (meshD T N) :=
    fun k => stCuts_step X (a_s := 0) (meshD_pos hT hN) k
  have hd : ∀ p : Tag, Pairwise fun i j : Fin m =>
      Disjoint (meshA (stCuts X (meshD T N) 0) (X.physical (meshD T N))
        (fun j k => b j + relFrozen ν T (meshD T N) k) W N i p)
        (meshA (stCuts X (meshD T N) 0) (X.physical (meshD T N))
        (fun j k => b j + relFrozen ν T (meshD T N) k) W N j p) := by
    intro p
    exact meshA_disjoint (cuts := stCuts X (meshD T N) 0)
      (dP := X.physical (meshD T N)) hstep hdP
      (c := fun j k => b j + relFrozen ν T (meshD T N) k) (W := W) (N := N) hsep p
  unfold trEvent
  have hind := blockFs_indep X (stCuts X (meshD T N) 0) (meshDP X T N)
    (fun j k => b j + relFrozen ν T (meshD T N) k) W N hd
  exact iIndepSet_of_iIndepFun_preimage
    (fun i => blockFs_meas X _ _ _ W N i) hind
    (fun _ => stairU_meas _ _ _ _ _)

set_option maxHeartbeats 1600000 in
lemma stair_events_at_T {Ω : Type*} [MeasurableSpace Ω] {X : Diagram Ω}
    {u ν θ T ε C A : ℝ} {k m : ℕ}
    (hm : ∀ s, 0 ≤ s → 0 ≤ affineMean X.law X.N X.B (u / X.d) s)
    (hc : ContinuousOn (affineMean X.law X.N X.B (u / X.d)) (Ici 0))
    (ht : Filter.Tendsto (fun s => affineMean X.law X.N X.B (u / X.d) s /
      s ^ ((3 : ℝ) / 4)) Filter.atTop (nhds 0))
    (hT : 0 < T) (hd1 : 1 ≤ D X u T) (hk1 : 1 ≤ k) (hC : 0 < C) (_hε : 0 < ε)
    (hkscale : C * (k : ℝ) ^ ((3 : ℝ) / 4) < ε * (k : ℝ))
    (hgrid : ∀ d : ℝ, 1 ≤ d → ∃ b : Fin m → ℤ,
      (∀ i, |(b i : ℝ)| + (C * (k : ℝ) ^ ((3 : ℝ) / 4) + 10) * d ≤ A * d) ∧
      (∀ i j, i ≠ j → 2 * (C * (k : ℝ) ^ ((3 : ℝ) / 4) + 10) * d + 2 <
        |(b i : ℝ) - (b j : ℝ)|))
    (hpath : ∃ E : Set Ω, MeasurableSet E ∧ 1 / 2 ≤ X.law.real E ∧
      ∀ᵐ ω ∂X.law, ω ∈ E → inStrip X (u + θ) ν ((k : ℝ) * T)
        (C * D X u ((k : ℝ) * T)) (C * D X u ((k : ℝ) * T)) 0 true ω) :
    ∃ (b : Fin m → ℤ) (E : Fin m → Set Ω),
      (∀ i, |(b i : ℝ)| + (C * (k : ℝ) ^ ((3 : ℝ) / 4) + 10) * D X u T ≤ A * D X u T) ∧
      (∀ i j, i ≠ j → 2 * (C * (k : ℝ) ^ ((3 : ℝ) / 4) + 10) * D X u T + 2 <
        |(b i : ℝ) - (b j : ℝ)|) ∧
      iIndepSet E X.law ∧
      ∀ i, MeasurableSet (E i) ∧ (1 / (2 * (k : ℝ)) : ℝ) ≤ X.law.real (E i) ∧
        ∀ᵐ ω ∂X.law, ω ∈ E i → inStrip X (u + θ) ν T
          ((C * (k : ℝ) ^ ((3 : ℝ) / 4) + 10) * D X u T) (ε * D X u T) (b i) false ω := by
  classical
  have hd0 : (0 : ℝ) ≤ D X u T := by linarith only [hd1]
  have hk_nat : 0 < k := by omega
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk_nat
  have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
  obtain ⟨b, hb1, hb2⟩ := hgrid (D X u T) hd1
  obtain ⟨N, hN1, hνdS0⟩ := exists_mesh_N ν T hT
  have hνdS : |ν| * meshD T N ≤ 1 := hνdS0
  have hoff_step : ∀ m', X.physical (((m' + 1 : ℕ) : ℝ) * meshD T N) =
      X.physical ((m' : ℝ) * meshD T N) + X.physical (meshD T N) := by
    intro m'
    have h := meshCuts_step X hT hN1 0 m'
    simpa only [meshCuts, zero_add, meshDP] using h
  have hoff_mono : Monotone (fun m : ℕ => X.physical ((m : ℝ) * meshD T N)) := by
    intro a b hab
    apply physical_mono_r X
    apply mul_le_mul_of_nonneg_right _ (meshD_pos hT hN1).le
    exact_mod_cast hab
  have hoffN : X.physical ((N : ℝ) * meshD T N) = X.physical T := by
    have h := meshCuts_last X (T := T) hN1 0
    simpa only [meshCuts, zero_add] using h
  have hoff : ∀ k' : Fin N, X.physical ((k'.val : ℝ) * meshD T N) +
      X.physical (meshD T N) ≤ X.physical T := by
    intro k'
    rw [← hoff_step k'.val, ← hoffN]
    exact hoff_mono (by omega : k'.val + 1 ≤ N)
  have hDscale : D X u ((k : ℝ) * T) ≤ (k : ℝ) ^ ((3 : ℝ) / 4) * D X u T :=
    D_mul_le X u hm hc ht hT hkR
  have hRin_le : C * D X u ((k : ℝ) * T) ≤
      (C * (k : ℝ) ^ ((3 : ℝ) / 4)) * D X u T := by
    have hmul := mul_le_mul_of_nonneg_left hDscale hC.le
    simpa only [mul_assoc] using hmul
  have hloss_le : (C * D X u ((k : ℝ) * T)) / (k : ℝ) ≤ ε * D X u T := by
    apply (div_le_iff₀ hkpos).mpr
    have hMle : C * (k : ℝ) ^ ((3 : ℝ) / 4) ≤ ε * (k : ℝ) := le_of_lt hkscale
    have h2 := mul_le_mul_of_nonneg_right hMle hd0
    have heq : (ε * (k : ℝ)) * D X u T = (ε * D X u T) * (k : ℝ) := by ring
    rw [heq] at h2
    exact hRin_le.trans h2
  have hW_le : (C * D X u ((k : ℝ) * T) + 3) + 2 ≤
      (C * (k : ℝ) ^ ((3 : ℝ) / 4) + 10) * D X u T := by
    have eL : (C * D X u ((k : ℝ) * T) + 3) + 2 =
        (C * D X u ((k : ℝ) * T)) + 5 := by ring
    have eR : (C * (k : ℝ) ^ ((3 : ℝ) / 4) + 10) * D X u T =
        ((C * (k : ℝ) ^ ((3 : ℝ) / 4)) * D X u T) + 10 * D X u T := by ring
    rw [eL, eR]
    linarith only [hRin_le, hd1]
  have hW_sep : 2 * (C * D X u ((k : ℝ) * T) + 3) < 2 * (C * (k : ℝ) ^ ((3 : ℝ) / 4) + 10) *
      D X u T + 2 := by
    have eL : 2 * (C * D X u ((k : ℝ) * T) + 3) = 2 * (C * D X u ((k : ℝ) * T)) + 6 := by ring
    have eR : 2 * (C * (k : ℝ) ^ ((3 : ℝ) / 4) + 10) * D X u T + 2 =
        2 * ((C * (k : ℝ) ^ ((3 : ℝ) / 4)) * D X u T) + 20 * D X u T + 2 := by ring
    rw [eL, eR]
    linarith only [hRin_le, hd1]
  have hsep : ∀ i j : Fin m, i ≠ j → ∀ k' : Fin N,
      2 * (C * D X u ((k : ℝ) * T) + 3) <
        |((b i + relFrozen ν T (meshD T N) k'.val : ℤ) : ℝ) -
          ((b j + relFrozen ν T (meshD T N) k'.val : ℤ) : ℝ)| := by
    intro i j hij k'
    have he : ((b i + relFrozen ν T (meshD T N) k'.val : ℤ) : ℝ) -
        ((b j + relFrozen ν T (meshD T N) k'.val : ℤ) : ℝ) =
        (b i : ℝ) - (b j : ℝ) := by push_cast; ring
    rw [he]
    exact hW_sep.trans (hb2 i j hij)
  have hInd : iIndepSet (fun i : Fin m =>
      trEvent X (u + θ) ν T N (C * D X u ((k : ℝ) * T) + 3)
        (ε * D X u T) b i) X.law :=
    trEvent_indep X (u + θ) ν T hT hN1 _ _ b hsep
  let j₀ : Fin k := ⟨0, hk_nat⟩
  let p_T := X.law.real (slEvent X (u + θ) ν T N (C * D X u ((k : ℝ) * T) + 3)
    (ε * D X u T) (pieceCentre (0 : ℤ) ν (k : ℝ) T j₀.val) ((j₀.val : ℝ) * T))
  have hprob_tr (i : Fin m) : X.law.real (trEvent X (u + θ) ν T N
      (C * D X u ((k : ℝ) * T) + 3) (ε * D X u T) b i) = p_T := by
    exact trEvent_prob_eq_sl X (u + θ) ν T hT hN1 _ _ b i _ _ hoff
  have hprob_sl (j : Fin k) : X.law.real (slEvent X (u + θ) ν T N
      (C * D X u ((k : ℝ) * T) + 3) (ε * D X u T)
      (pieceCentre (0 : ℤ) ν (k : ℝ) T j.val) ((j.val : ℝ) * T)) = p_T := by
    exact slEvent_prob_eq X (u + θ) ν T hT hN1 _ _ _ _ _ _ hoff
  obtain ⟨E0, hE0m, hE0p, hE0ae⟩ := hpath
  have hsub_ae : ∀ᵐ ω ∂X.law, ω ∈ E0 →
      ω ∈ (⋃ j : Fin k, slEvent X (u + θ) ν T N (C * D X u ((k : ℝ) * T) + 3)
        (ε * D X u T) (pieceCentre (0 : ℤ) ν (k : ℝ) T j.val) ((j.val : ℝ) * T)) := by
    filter_upwards [search_event X.clocks.1, hE0ae] with ω hgood hωE
    intro hmem
    obtain ⟨jf, hspf⟩ := piece_slab_data hgood.1 hk1 hT (hωE hmem)
    have hW_sub : (C * D X u ((k : ℝ) * T) + 1) + 2 =
        C * D X u ((k : ℝ) * T) + 3 := by ring
    have hW_le2 : (C * D X u ((k : ℝ) * T) + 1) + 2 ≤ C * D X u ((k : ℝ) * T) + 3 :=
      le_of_eq hW_sub
    have hmemU := tupleGood_of_slab (i := 0) (W := C * D X u ((k : ℝ) * T) + 3)
      (loss0 := ε * D X u T) hgood.1.1 hT hN1 hνdS hW_le2 hloss_le hspf
    exact Set.mem_iUnion.mpr ⟨jf, by exact hmemU⟩
  have hsum_le : X.law.real (⋃ j : Fin k, slEvent X (u + θ) ν T N
      (C * D X u ((k : ℝ) * T) + 3) (ε * D X u T)
      (pieceCentre (0 : ℤ) ν (k : ℝ) T j.val) ((j.val : ℝ) * T)) ≤ (k : ℝ) * p_T := by
    have h1 := measureReal_iUnion_fintype_le (μ := X.law)
      (fun j : Fin k => slEvent X (u + θ) ν T N (C * D X u ((k : ℝ) * T) + 3)
        (ε * D X u T) (pieceCentre (0 : ℤ) ν (k : ℝ) T j.val) ((j.val : ℝ) * T))
    have h2 : (∑ j : Fin k, X.law.real (slEvent X (u + θ) ν T N
        (C * D X u ((k : ℝ) * T) + 3) (ε * D X u T)
        (pieceCentre (0 : ℤ) ν (k : ℝ) T j.val) ((j.val : ℝ) * T))) =
        (k : ℝ) * p_T := by
      simp_rw [hprob_sl]
      simp
    exact h1.trans (le_of_eq h2)
  have hE_le : X.law.real E0 ≤ X.law.real (⋃ j : Fin k, slEvent X (u + θ) ν T N
      (C * D X u ((k : ℝ) * T) + 3) (ε * D X u T)
      (pieceCentre (0 : ℤ) ν (k : ℝ) T j.val) ((j.val : ℝ) * T)) :=
    ENNReal.toReal_mono (measure_ne_top X.law _) (measure_mono_ae hsub_ae)
  have hkp : (1 / 2 : ℝ) ≤ (k : ℝ) * p_T := hE0p.trans (hE_le.trans hsum_le)
  refine ⟨b, fun i => trEvent X (u + θ) ν T N (C * D X u ((k : ℝ) * T) + 3)
    (ε * D X u T) b i, hb1, hb2, hInd, ?_⟩
  intro i
  have hp_prob : (1 / (2 * (k : ℝ)) : ℝ) ≤ X.law.real (trEvent X (u + θ) ν T N
      (C * D X u ((k : ℝ) * T) + 3) (ε * D X u T) b i) := by
    rw [hprob_tr i]
    have hk2 : (0 : ℝ) < 2 * (k : ℝ) := by positivity
    rw [div_le_iff₀ hk2]
    have he : p_T * (2 * (k : ℝ)) = 2 * ((k : ℝ) * p_T) := by ring
    rw [he]
    linarith only [hkp]
  refine ⟨trEvent_meas X (u + θ) ν T N _ _ b i, hp_prob, ?_⟩
  unfold trEvent
  filter_upwards [regular_ae X.clocks.1] with ω hr hin
  have hsp := tupleGood_imp_slab (c := relFrozen ν T (meshD T N))
    (dt := fun k => b i + relFrozen ν T (meshD T N) k)
    (z_off := b i) (a_base := X.physical 0)
    (R := (C * (k : ℝ) ^ ((3 : ℝ) / 4) + 10) * D X u T)
    (loss := ε * D X u T) (Rad_gap := 2)
    (W := C * D X u ((k : ℝ) * T) + 3) hr (stCuts_mono X (meshD_pos hT hN1))
    (stCuts_step X (a_s := 0) (meshD_pos hT hN1))
    (stCuts_zero X (meshD T N) 0)
    (stCuts_last X hN1 0)
    hN1 (fun j => by ring)
    (fun k => blockFs_tracks X (stCuts X (meshD T N) 0) (meshDP X T N)
      (fun j k => b j + relFrozen ν T (meshD T N) k) _ N i k ω)
    hW_le (fun j hj s hs h1 h2 =>
      meshCuts_hline X hT hN1 hνdS (X.physical 0) hj hs h1 h2)
    (fun pos wts lists h => by exact h) hin
  have hsp0 : SlabStripProp X (X.N ω) (marks (X.B ω)) 0 (u + θ) ν T
      ((C * (k : ℝ) ^ ((3 : ℝ) / 4) + 10) * D X u T) (ε * D X u T) (b i) := by
    rw [← physical_zero_a3 X]
    exact hsp
  exact slabStripProp_zero_imp_inStrip hsp0

end A3
end Rays
end TetrominoDeposition.Speed
