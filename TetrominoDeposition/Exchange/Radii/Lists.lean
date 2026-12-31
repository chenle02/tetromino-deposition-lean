/-
Le Chen. `ListSupply`: the clauses `Locality` and `Shells` for the patches at all radii
of the list, from the results at one radius. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Exchange.Radii.ListTarget
import TetrominoDeposition.Exchange.Radii.Null
import TetrominoDeposition.Exchange.Radii.Shell
import TetrominoDeposition.Exchange.Radii.Scarce
import TetrominoDeposition.Exchange.Radii.Trust
import TetrominoDeposition.Exchange.Radii.Parity

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter

namespace TetrominoDeposition.Exchange.Radii

open Shells
open Shells.Variables (Scales Readers LocalTests side)
open Cell (AxisZ Copies Horizon Tag)
open Graphical (Counts)
open Match (hole Adds)

lemma radius_pos (j : ℕ) : 0 < Variables.radius j := by unfold Variables.radius; positivity

lemma level_anti (ρ n : ℝ) : StrictAnti (level ρ n) := by
  intro i j hij
  have := level_gap (ρ := ρ) (n := n) (i := i) (j := j) (b := 1) hij
  omega

lemma sooner_gap {ρ : ℝ} {n b : ℕ} {i : Fin (Ordered.dyadicCount n ρ)} {j : ℕ}
    (hj : j ∈ sooner ρ n b i) : level ρ n i + b ≤ j := by
  obtain ⟨a, ha, rfl⟩ := hj
  exact level_gap ha

variable {C : ℝ → ℤ → AxisZ → AxisZ} {A : ℝ} {G : Set Pairs} {swap : Horizon → Pairs → Pairs}
  {fill : Horizon → Pairs → Clock × Clock → Pairs} {U : Readers} {σ Z D h : ℝ}

/-- The inner shell tests are kept by the exchange at this and every smaller radius. -/
lemma inside_swap {S : Scales} {M : Measure Copies} (op : Operations C A G swap fill)
    (hU : LocalTests S.B M U) (hD : 1 ≤ D) {l j : ℕ} (hl : l ≤ j) (z : Pairs) :
    view C A (swap (hole S (Variables.radius l) D 1) z) ∈ Variables.inside U σ Z D h j ↔
      view C A z ∈ Variables.inside U σ Z D h j := by
  rw [hole_cylinder]
  refine swap_test op (fun X => ?_) z
  simp only [Variables.inside, Variables.test, mem_ofPred_eq, hU.invariant D hD _ j l hl X]

/-- The shell event of a patch is the whole test at the points of K. -/
lemma event_good {S : Scales} {M : Measure Copies} (hU : LocalTests S.B M U) (hD : 1 ≤ D)
    {j : ℕ} {K : Set Pairs} {z : Pairs} :
    z ∈ (view C A ⁻¹' Variables.inside U σ Z D h j ∩ K) ∩
        view C A ⁻¹' Variables.outside U σ Z D h j ↔
      view C A z ∈ Variables.good U σ Z D j ∧ z ∈ K := by
  rw [(hU.split D hD σ Z h j).2.2.2.2]
  simp only [mem_inter_iff, mem_preimage]
  tauto

/-- The excess of the shell events is that of the shell tests, up to a null set. -/
lemma excess_null {P : Measure Pairs} {ρ n : ℝ} {K : Set Pairs} (hK : ∀ᵐ z ∂P, z ∈ K)
    {E : Fin (Ordered.dyadicCount n ρ) → Set Pairs}
    (hE : ∀ i, ∀ z ∈ K, z ∈ E i ↔ z ∈ shellAt C A U σ Z D ρ n i) :
    P.real (Ordered.excess E) = P.real (Ordered.excess (shellAt C A U σ Z D ρ n)) := by
  classical
  refine measureReal_congr (hK.mono fun z hz => ?_)
  have e : Ordered.failures E z = Ordered.failures (shellAt C A U σ Z D ρ n) z :=
    Finset.sum_congr rfl fun i _ => by simp only [hE i z hz]
  simp only [Ordered.excess, mem_ofPred_eq, e]

theorem listSupply : ListSupply := by
  intro α μ _ N B Rd hs C hC hm S v hS U σ hU hR e M q ε he hM hq hε
  obtain ⟨b, hb, hbe⟩ := ((guard_rare Rd hC hm hU hR ((M+1)/q) (pow_pos hε 200)).and
    (eventually_ge_atTop (e+1))).exists
  refine ⟨b, by omega, ?_⟩
  intro D Z good' hD hZ hg' ρ n hl A l good G swap fill τ _ hF op law wt w L E Φ h hT R _ κ _
    pts c H hc η hme hfr K₀ hK₀
  have h0 : 0 < h := by positivity
  have hh : h < 1/2 := by
    have h1 : (2:ℝ)^2 ≤ 2^e := pow_le_pow_right₀ (by norm_num) he
    have h2 : h ≤ 1/2^2 := one_div_le_one_div_of_le (by norm_num) h1
    norm_num at h2 ⊢
    linarith
  have hb2 : 2 ≤ h * 2^b := by
    have h1 : (2:ℝ)^(e+1) ≤ 2^b := pow_le_pow_right₀ (by norm_num) hbe
    have h2 : h * 2^(e+1) = 2 := by
      change 1/2^e * (2:ℝ)^(e+1) = 2
      rw [pow_succ]; field_simp
    have := mul_le_mul_of_nonneg_left h1 h0.le
    linarith
  have hD0 : 0 ≤ D := by linarith
  let r (i : Fin (Ordered.dyadicCount n ρ)) : ℝ := Variables.radius (level ρ n i)
  have hr i : 0 < r i := radius_pos _
  have hW i : 0 ≤ S.W (r i) := sq_nonneg _
  have hl1 i : 1 ≤ level ρ n i := by have := hl i; omega
  have hhr i : h * r i = Variables.radius (level ρ n i - e) := by
    have h1 : level ρ n i = (level ρ n i - e) + e := by have := hl i; omega
    change 1/2^e * (2:ℝ)^(level ρ n i) = 2^(level ρ n i - e)
    conv_lhs => rw [h1, pow_add]
    field_simp
  obtain ⟨K, hKs, hKm, hKa, hKi⟩ := shell_conull op law
    (fun i : Fin (Ordered.dyadicCount n ρ) => hole S (Variables.radius (level ρ n i)) D 1)
    (c := K₀ ∩ ⋂ i, Plain C A G good' (h * r i)) (by
      filter_upwards [hK₀, ae_all_iff.2 fun i => plain_ae (A := A) Rd hC hm law hg' (h * r i)]
        with z h1 h2
      exact ⟨h1, mem_iInter.2 h2⟩)
  refine ⟨K, fun z hz => ⟨(hKs hz).1.1, (hKs hz).2⟩, hKm, hKa, ?_⟩
  intro ready T hV p hsh hgd
  have hview := Ops.view_meas hm A
  have hin i : MeasurableSet (Variables.inside U σ Z D h (level ρ n i)) :=
    (hU.split D hD σ Z h _).2.1
  have hout i : MeasurableSet (Variables.outside U σ Z D h (level ρ n i)) :=
    (hU.split D hD σ Z h _).2.2.1
  -- the output of the change has a density at every radius
  have dens i : ((Ordered.jointLaw τ μ).prod κ).map (output hC A fill (hole S (r i) D 2) (c i)) ≤
      (ENNReal.ofReal M + 1) • Ordered.jointLaw τ μ := by
    obtain ⟨C', -, hC', hsh'⟩ := axisShift.{0}
    exact output_law hC hC' hm op (H i).meas μ τ κ
      (fun a d => by rw [Rd.law]; exact (hsh' α Clock μ N B Rd.clocks a d).1) (hc i)
  have ho i : Measurable (output hC A fill (hole S (r i) D 2) (c i)) :=
    output_meas hC hm op (H i).meas
  have reads i : ∀ x y : Pairs, (∀ k t j, |t| ≤ r i/2 →
      (Launch (side k (view C A x)) t j ↔ Launch (side k (view C A y)) t j)) →
        view C A x ∈ Variables.inside U σ Z D h (level ρ n i) →
          view C A y ∈ Variables.inside U σ Z D h (level ρ n i) :=
    inside_reads hC rfl (hr i) hh
  have ops i : (p i).Operations ((τ.prod τ).prod (μ.prod μ)) (μ.prod μ) κ wt :=
    patch_operations hC hm hF hs op law (hr i) h0 hh (hW i) (H i) (dens i) hKa (reads i)
      ((hview (hin i)).inter hKm) (hview (hout i)) (hview (strips_meas hU hD))
      (outside_reads op rfl (hhr i)) (guard_reads hC op (hl1 i) rfl hh)
  have ren i := renews_ae (b := hole S (r i) D h) (b' := hole S (r i) D 2) hC (H i) law (ho i)
    (dens i) hKa (reads i)
  -- the new point lies in K as well
  have stay i : ∀ᵐ z ∂(Ordered.jointLaw τ μ).prod κ, z.1 ∈ K ∧ (p i).d.output z ∈ K := by
    have hac := (Measure.absolutelyContinuous_of_le_smul (dens i)).ae_le hKa
    filter_upwards [ae_of_ae_map (ho i).aemeasurable hac,
      Measure.quasiMeasurePreserving_fst.ae hKa] with z h1 h2
    refine ⟨h2, ?_⟩
    rcases renewed_or (ν := μ.prod μ) (fill := fill (hole S (r i) D h))
      (T := view C A ⁻¹' Variables.inside U σ Z D h (level ρ n i) ∩ K)
      (out := output hC A fill (hole S (r i) D 2) (c i)) z with g | g
    · exact (congrArg (· ∈ K) g).mpr h2
    · exact (congrArg (· ∈ K) g).mpr h1
  have low {i j : Fin (Ordered.dyadicCount n ρ)} (hij : i.val + b ≤ j.val) :
      level ρ n j ≤ level ρ n i := by
    have := level_gap (ρ := ρ) (n := n) hij
    omega
  constructor
  · refine
      { regular := hV
        operations := ops
        guard := hgd
        parity := ?_
        earlier := fun j => ?_ }
    · have := parity_clause (A := A) (τ := τ) (ρ := κ) (q := q) paritySupply Rd hC hm
        (level_anti ρ n) hl1 (σ := σ) (Z := Z) hU hD (J := sooner ρ n b) H
        (d := fun i => (p i).d) (fun i => rfl) (fun i => (ops i).output)
        (fun i => output_plain Rd hC hm op law (hr i) hh (hW i) (H i) (hc i) (ren i))
      simp only [hgd]
      exact this
    · filter_upwards [stay j] with z hz g g' i hij
      have hj : level ρ n i ∈ sooner ρ n b j := ⟨i, hij, rfl⟩
      exact earlier_kept hC op (H j) (hW j) (hl1 j) rfl (holes_double hS hD0 hb2 hij)
        hj hz.1 hz.2 g g'
  · refine
      { event := hsh
        frequency := ?_
        paths := fun i x hx => ?_
        invariant := fun i x => ?_
        nested := fun i j hij => ?_
        rare := ae_of_all _ fun o i => ?_ }
    · have e1 := excess_null (C := C) (A := A) (U := U) (σ := σ) (Z := Z) (D := D) hKa
        (E := T.shell) fun i z hz => by
          rw [hsh i]
          exact not_congr ((event_good hU hD).trans (and_iff_left hz))
      exact e1.le.trans (shell_frequency (view_reads Rd hC hm A τ) hme hfr)
    · obtain ⟨h1, h2⟩ := (event_good hU hD).1 hx
      exact paths_admitted hC op (hT i) (mem_iInter.1 (hKs h2).1.2 i) h1
    · exact and_congr (inside_swap op hU hD le_rfl x) (hKi i x)
    · exact nested op (holes_nested hS hD0 (by linarith) hij) fun z =>
        and_congr (inside_swap op hU hD (low hij) z) (hKi j z)
    · exact hb D hD Z hZ _ _ (fun j hj => sooner_gap hj) A o

end TetrominoDeposition.Exchange.Radii
