/-
Le Chen. `AgeListSupply`, the clauses `Locality` and `Shells`
for the patches at all radii of the list, with a separation b that is common to all fractions.
Book, Chapter 19. After `Exchange/Radii/Lists`.
-/
module

public import TetrominoDeposition.Mix.Realize.Interface
import TetrominoDeposition.Mix.Realize.Admitted
import TetrominoDeposition.Mix.Realize.Frequency
import TetrominoDeposition.Mix.Realize.Guard
import TetrominoDeposition.Mix.Realize.Holes
import TetrominoDeposition.Mix.Realize.Rare
import TetrominoDeposition.Exchange.Radii.Lists
import TetrominoDeposition.Exchange.Radii.Null

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter

namespace TetrominoDeposition.Mix.Realize

open Ages (Diagram)
open Exchange
open Exchange.Radii hiding radius inside_reads outside_reads guard_reads earlier_kept
  parity_clause holes_nested guard_rare
open Exchange.Match (hole Adds)
open Shells
open Shells.Variables (side radius)
open Cell (Copies)

/-- The clauses `Locality` and `Shells` over the list, for all fractions. -/
theorem ageListSupply : AgeListSupply := by
  intro F κ Z hκ hZ e M q ε he hM hq hε
  obtain ⟨b, hb, hbe⟩ := ((guard_rare (F := F) hκ hZ ((M+1)/q) (pow_pos hε 200)).and
    (eventually_ge_atTop (e+1))).exists
  refine ⟨b, by omega, ?_⟩
  intro X Rd C hC hm A t₀ D U hA hD hU hR ρ n hn hl hlt E Φ h hT H l good G swap fill τ _ hF op law
    wt w L R _ θ _ pts c hadd hc η hfr K₀ hK₀
  have := X.prob
  have hs : Measurable (Cell.stored X.N X.B) := Cell.stored_meas X.clocks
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
  let W := ageScales X A
  let r (i : Fin (Ordered.dyadicCount n ρ)) : ℝ := ageRadius X (level ρ n i)
  have hr i : 0 < r i := ageRadius_pos _
  have hW i : 0 ≤ W.W (r i) := width_nonneg _
  have hl1 i : 1 ≤ level ρ n i := by have := hl i; omega
  have hhr i : h * radius (level ρ n i) = radius (level ρ n i - e) := by
    have h1 : level ρ n i = (level ρ n i - e) + e := by have := hl i; omega
    change 1/2^e * (2:ℝ)^(level ρ n i) = 2^(level ρ n i - e)
    conv_lhs => rw [h1, pow_add]
    field_simp
  have ha i : Adds W (r i) D (pts i) (c i) := adds_units (hadd i)
  let good' : Set Copies := {z | ∀ i : Fin (Ordered.dyadicCount n ρ),
    z ∈ shellsGood X U κ Z (level ρ n i) → PathTests X A t₀ D E Φ h n (level ρ n i) z}
  obtain ⟨K, hKs, hKm, hKa, hKi⟩ := shell_conull op law
    (fun i : Fin (Ordered.dyadicCount n ρ) => hole W (r i) D 1)
    (c := K₀ ∩ ⋂ i, Plain C H G good' (h * r i)) (by
      filter_upwards [hK₀, ae_all_iff.2 fun i =>
        plain_ae (A := H) (good' := good') Rd hC hm law hT (h * r i)] with z h1 h2
      exact ⟨h1, mem_iInter.2 h2⟩)
  refine ⟨K, fun z hz => ⟨(hKs hz).1.1, (hKs hz).2⟩, hKm, hKa, ?_⟩
  intro ready T hV p hsh hgd
  have hview := Ops.view_meas hm H
  have hin i : MeasurableSet (ageInside X U κ Z h (level ρ n i)) := inside_meas hU h _
  have hout i : MeasurableSet (ageOutside X U κ Z h (level ρ n i)) := outside_meas hU h _
  -- the output of the change has a density at every radius
  have dens i : ((Ordered.jointLaw τ X.law).prod θ).map
      (output hC H fill (hole W (r i) D 2) (c i)) ≤
        (ENNReal.ofReal M + 1) • Ordered.jointLaw τ X.law := by
    obtain ⟨C', -, hC', hsh'⟩ := axisShift.{0}
    exact output_law hC hC' hm op (ha i).meas X.law τ θ
      (fun a d => by rw [Rd.law]; exact (hsh' X.α Clock X.law X.N X.B Rd.clocks a d).1) (hc i)
  have ho i : Measurable (output hC H fill (hole W (r i) D 2) (c i)) :=
    output_meas hC hm op (ha i).meas
  have reads i : ∀ x y : Pairs, (∀ k t j, |t| ≤ r i/2 →
      (Launch (side k (view C H x)) t j ↔ Launch (side k (view C H y)) t j)) →
        view C H x ∈ ageInside X U κ Z h (level ρ n i) →
          view C H y ∈ ageInside X U κ Z h (level ρ n i) :=
    inside_reads hC rfl (hr i) hh
  have ops i : (p i).Operations ((τ.prod τ).prod (X.law.prod X.law)) (X.law.prod X.law) θ wt :=
    patch_operations hC hm hF hs op law (hr i) h0 hh (hW i) (ha i) (dens i) hKa (reads i)
      ((hview (hin i)).inter hKm) (hview (hout i)) (hview (strips_meas hU _ _))
      (outside_reads op rfl (hhr i)) (guard_reads hC op (hl1 i) rfl hh)
  have ren i := renews_ae (b := hole W (r i) D h) (b' := hole W (r i) D 2) hC (ha i) law (ho i)
    (dens i) hKa (reads i)
  -- the new point lies in K as well
  have stay i : ∀ᵐ z ∂(Ordered.jointLaw τ X.law).prod θ, z.1 ∈ K ∧ (p i).d.output z ∈ K := by
    have hac := (Measure.absolutelyContinuous_of_le_smul (dens i)).ae_le hKa
    filter_upwards [ae_of_ae_map (ho i).aemeasurable hac,
      Measure.quasiMeasurePreserving_fst.ae hKa] with z h1 h2
    refine ⟨h2, ?_⟩
    rcases renewed_or (ν := X.law.prod X.law) (fill := fill (hole W (r i) D h))
      (T := view C H ⁻¹' ageInside X U κ Z h (level ρ n i) ∩ K)
      (out := output hC H fill (hole W (r i) D 2) (c i)) z with g | g
    · exact (congrArg (· ∈ K) g).mpr h2
    · exact (congrArg (· ∈ K) g).mpr h1
  have gap {i j : Fin (Ordered.dyadicCount n ρ)} (hij : i.val + b ≤ j.val) :
      level ρ n j + b ≤ level ρ n i := level_gap hij
  constructor
  · refine
      { regular := hV
        operations := ops
        guard := hgd
        parity := ?_
        earlier := fun j => ?_ }
    · have := parity_clause (X := X) (H₀ := A) (A := H) (τ := τ) (ρ := θ) (q := q) Rd hC hm
        (level_anti ρ n) hl1 (κ := κ) (Z := Z) hU (J := sooner ρ n b) ha
        (d := fun i => (p i).d) (fun i => rfl) (fun i => (ops i).output)
        (fun i => output_plain Rd hC hm op law (hr i) hh (hW i) (ha i) (hc i) (ren i))
      simp only [hgd]
      exact this
    · filter_upwards [stay j] with z hz g g' i hij
      have hj : level ρ n i ∈ sooner ρ n b j := ⟨i, hij, rfl⟩
      exact earlier_kept hC op (ha j) (hW j) (hl1 j) rfl
        (holes_nested hA hD0 h0.le hb2 (gap hij) (hlt j)) hj hz.1 hz.2 g g'
  · refine
      { event := hsh
        frequency := ?_
        paths := fun i x hx => ?_
        invariant := fun i x => ?_
        nested := fun i j hij => ?_
        rare := ae_of_all _ fun o i => ?_ }
    · refine list_frequency (view_reads Rd hC hm H τ) hU hfr hKa fun i z hz => ?_
      rw [hsh i]
      exact not_congr (event_age.trans (and_iff_left hz))
    · obtain ⟨h1, h2⟩ := event_age.1 hx
      have h3 := mem_iInter.1 (hKs h2).1.2 i
      exact list_admitted hC op (hlt i) h3 (h3.2.1 i h1)
    · exact and_congr (age_swap op hU le_rfl (hlt i) x) (hKi i x)
    · have h1 : level ρ n j ≤ level ρ n i := by have := gap hij; omega
      exact nested op (holes_nested hA hD0 h0.le (by linarith) (gap hij) (hlt j)) fun z =>
        and_congr (age_swap op hU h1 (hlt j) z) (hKi j z)
    · exact hb X Rd C hC hm A t₀ D U hU hR _ _ (fun j hj => sooner_gap hj) H o

end TetrominoDeposition.Mix.Realize
