/- Le Chen. Square M1, P:sh-mixed. Book, Chapter 20. -/
module

public import TetrominoDeposition.Sh.FlatComparison.Compare
public import TetrominoDeposition.Sh.FlatComparison.Gap
public import TetrominoDeposition.Sh.FlatComparison.Shift
public import TetrominoDeposition.Sh.FlatComparison.Prices

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Set Filter
open scoped Classical ENNReal Topology

namespace TetrominoDeposition.Sh.FlatComparison
open Graphical Shells Anchor Cuts Gaussian
open Shells.Variables (Scales)
universe u

open Gaussian.FlatProof Cell

/-- Translate the left list by its last site before comparing the two
prices. The reference always uses the singleton at zero. -/
lemma pair {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N : Ω → Counts} {S : Scales} {n m d k : ℕ} {ρ g b₀ E Cosc : ℝ} {K : ℕ → ℝ}
    (law : AnchorLaws.{u}) (hN : Clocks P N)
    (hosq : OscSq.{u} K Cosc)
    (hsp : SpatialMoments P (field N (Swap.horizon ρ n).toNNReal) K)
    (hc : CompareAt S P N n ρ g b₀ E) (hE : 0 ≤ E)
    (hm1 : 1 ≤ m) (h2mn : 2*m ≤ n) (hg : 0 < g) (hWm : (m:ℝ) ≤ S.W n)
    (hd : 1 ≤ d) (hLn : (n:ℝ)^(-g)*S.W n/4 ≤ (d:ℝ)) (hkm : k ≤ m)
    {I_list : Finset ℤ} (hI_list : I_list.Nonempty)
    (hsubI_list : I_list ⊆ Finset.Icc (-(m : ℤ)) 0)
    {f : ℤ → ℝ} (hfnorm : I_list.sup' hI_list f = 0) :
    let F := field N (Swap.horizon ρ n).toNNReal
    let X := fun ω => (offered I_list hI_list f (F ω) - F ω 0) * (F ω k - F ω 0)
    Integrable X P ∧ |∫ ω, X ω ∂P| ≤ m * E + Cosc * m * √((d:ℝ)/m) := by
  let T := (Swap.horizon ρ n).toNNReal
  let prof := field N T
  let It := Swap.table P N b₀
  have hn1 : 1 ≤ n := by omega
  set t : ℤ := I_list.max' hI_list with htdef
  obtain ⟨hsubAsh0, hmaxAsh0⟩ := shifted_list_subset_and_max hI_list hsubI_list
  have hsubAsh' : I_list.image (fun i => i - t) ⊆ Finset.Icc (-(m : ℤ)) 0 := by exact hsubAsh0
  have hmaxAsh' : (I_list.image (fun i => i - t)).max' (hI_list.image _) = 0 := by exact hmaxAsh0
  have ht0 : t ≤ 0 := by
    apply Finset.max'_le
    intro b hb
    exact (Finset.mem_Icc.mp (hsubI_list hb)).2
  have ht_lower : -(m : ℤ) ≤ t := by
    have htmem : t ∈ I_list := I_list.max'_mem hI_list
    exact (Finset.mem_Icc.mp (hsubI_list htmem)).1
  have hf_sh : (I_list.image (fun i => i - t)).sup' (hI_list.image _) (fun a => f (a + t)) = 0 :=
    offered_sup'_shift_zero I_list hI_list f t hfnorm
  have hIdent := stationarity law hN T t
  have hprof_ae : ∀ i, AEMeasurable (fun ω => prof ω i) P :=
    hIdent.aemeasurable_snd.eval
  have hDQ := all_diff_sq_int hosq P hsp hprof_ae
  have hSQ : ∀ (A : Finset ℤ) (hA : A.Nonempty), A ⊆ Finset.Icc (-(m : ℤ)) 0 →
      ∀ (f : ℤ → ℝ), A.sup' hA f = 0 → ∀ (c : ℤ),
        Integrable (fun ω => (offered A hA f (prof ω) - prof ω c) ^ 2) P := by
    intro A hA hsub f hf
    exact all_offered_cut_sq_int hosq P hsp hprof_ae hA f hm1 hsub hf
  constructor
  · exact integrable_mul_of_sq (factor_aesm_offered hprof_ae I_list hI_list f)
      (factor_aesm_diff hprof_ae (k : ℤ) 0) (hSQ _ hI_list hsubI_list f hfnorm 0) (hDQ _ _)
  have hjd : ∀ j ∈ Finset.Ico (min d k) k, j ∈ Finset.Ico d k := by
    intro j hj
    have := Finset.mem_Ico.mp hj
    rw [Finset.mem_Ico]
    omega
  have hal := fun j hj => (allowed_pair (W := fun n : ℕ => S.W n) (f := f)
    hn1 h2mn hg hWm hI_list hsubI_list hsubAsh' hmaxAsh' ht0 ht_lower hd hLn hkm (hjd j hj)).2.2
  refine gap_bound P hosq hsp hprof_ae hSQ hDQ hI_list (min_le_right d k) hkm hsubI_list
    hfnorm hm1 hd (min_le_left d k) (It:=It) (ρ:=ρ) (n:=n) (Nreal:=Swap.horizon ρ n)
    (t:=t) hE ?_ ?_ ?_
  · intro j hj
    exact (hc _ _ (hal j hj).1 (hal j hj).2).2
  · intro j hj
    refine left_price_translated P hprof_ae hSQ hI_list hsubAsh' hf_sh hsubI_list hfnorm
      (j:=j) (j':=(j:ℤ)-t) (It:=It) (ρ:=ρ) (n:=n) (Nreal:=Swap.horizon ρ n) rfl ?_ hIdent
    exact price hN T _ (hI_list.image _) (fun a => f (a+t)) ((j:ℤ)-t)
      (hc _ _ (hal j hj).1 (hal j hj).2).1
  · intro j hj
    refine reference_price_integral P hDQ (j:=j) (It:=It) (ρ:=ρ) (n:=n)
      (Nreal:=Swap.horizon ρ n) ?_
    exact price hN T {0} (Finset.singleton_nonempty 0) (fun _ => 0) j
      (hc _ _ (hal j hj).2 (hal j hj).1).1

end TetrominoDeposition.Sh.FlatComparison
