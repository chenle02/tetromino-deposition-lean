/-
Le Chen. Confined heights at distant endpoints are independent. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Cell.SquareBlocksLocal
public import TetrominoDeposition.Cell.AvoidFamily
public import TetrominoDeposition.Cell.BoxColumns
public import TetrominoDeposition.Cell.SiteRows
public import TetrominoDeposition.Cell.FixedVarianceSites
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace TetrominoDeposition.Cell.SquareBlocksProof

open Graphical Endgame Chord

/-- A list of moves gives an admissible path from y whose sites stay within r. -/
def confinedMoves (y : ℤ) (r : ℝ) (s : Time) (x : Counts × Bits) (l : List ℤ) : Prop :=
  Within .path y r (wordValue y l) ∧ avoidIndex (fun _ => ∅) x.1 x.2 s true s y l

open Classical in
/-- The confined height as a countable supremum of measurable terms. -/
def confinedRead (y : ℤ) (r : ℝ) (s : Time) (x : Counts × Bits) : ℝ :=
  ⨆ l : List ℤ, if confinedMoves y r s x l then ((l.count 0 : ℕ) : ℝ) else 0

lemma confinedRead_meas (y : ℤ) (r : ℝ) (s : Time) : Measurable (confinedRead y r s) := by
  classical
  refine Measurable.iSup fun l => ?_
  refine Measurable.ite ?_ measurable_const measurable_const
  exact (MeasurableSet.const _).inter
    (avoid_index_meas (F := fun _ => ∅) (fun _ => ordConnected_empty) s measurable_const true y l)

lemma moves_iff {n : Counts} (hn : good n) (b : Bits) {y : ℤ} {r : ℝ} {s : Time} {l : List ℤ} :
    confinedMoves y r s (n,b) l ↔
      wordValue y l ∈ {p ∈ routes n (marks b) 0 s y | Within .path y r p} := by
  have h : avoidIndex (fun _ => ∅) n b s true s y l ↔
      wordValue y l ∈ routes n (marks b) 0 s y := by
    rw [avoid_index_iff hn.1 le_rfl]
    constructor
    · intro h
      obtain ⟨x, k, hk⟩ := avoiding_route h
      rw [← route_value hk]
      exact hk
    · intro h
      exact unrestricted_avoid h rfl
  exact ⟨fun hl => ⟨h.mp hl.2, hl.1⟩, fun hl => ⟨hl.2, h.mpr hl.1⟩⟩

lemma confined_eq {n : Counts} (hn : good n) (b : Bits) (y : ℤ) (r : ℝ) (s : Time) :
    limited .path y r n b s 0 = confinedRead y r s (n,b) := by
  classical
  set A := {p ∈ routes n (marks b) 0 s y | Within .path y r p} with hA
  have hfin : (Endgame.offer 0 '' A).Finite :=
    ((path_formula hn (marks b) 0 s bot_le y).1.subset (sep_subset _ _)).image _
  have hval : ∀ p ∈ A, p = wordValue y p.1 := fun p hp => route_value hp.1
  have hoff : ∀ l : List ℤ, Endgame.offer 0 (wordValue y l) = ((l.count 0 : ℕ) : ℝ) := fun l => by
    simp [Endgame.offer, wordValue]
  have hbdd : BddAbove (range fun l : List ℤ =>
      if confinedMoves y r s (n,b) l then ((l.count 0 : ℕ) : ℝ) else 0) := by
    obtain ⟨C, hC⟩ := hfin.bddAbove
    refine ⟨max C 0, ?_⟩
    rintro _ ⟨l, rfl⟩
    dsimp only
    split_ifs with h
    · exact (hC ⟨_, (moves_iff hn b).mp h, hoff l⟩).trans (le_max_left _ _)
    · exact le_max_right _ _
  have h0 : 0 ≤ confinedRead y r s (n,b) := by
    refine Real.iSup_nonneg fun l => ?_
    split_ifs
    · positivity
    · exact le_rfl
  rw [limited]
  refine le_antisymm ?_ ?_
  · refine Real.sSup_le ?_ h0
    rintro _ ⟨p, hp, rfl⟩
    have h1 : confinedMoves y r s (n,b) p.1 :=
      (moves_iff hn b).mpr (by rw [← hval p hp]; exact hp)
    rw [hval p hp, hoff]
    refine le_trans ?_ (le_ciSup hbdd p.1)
    rw [ite_eq_left h1]
  · refine Real.iSup_le (fun l => ?_) ?_
    · split_ifs with h
      · exact le_csSup hfin.bddAbove ⟨_, (moves_iff hn b).mp h, hoff l⟩
      · refine Real.sSup_nonneg ?_
        rintro _ ⟨p, hp, rfl⟩
        rw [hval p hp, hoff]; positivity
    · refine Real.sSup_nonneg ?_
      rintro _ ⟨p, hp, rfl⟩
      rw [hval p hp, hoff]; positivity

/-- The clock and marks at one site. -/
abbrev SiteData := (Time → ℕ) × (ℕ → Bool)

def siteData (Λ : Finset ℤ) (n : Counts) (b : Bits) (i : Λ) : SiteData := (n i, siteBits b i)

/-- The data at the sites of Λ, with silent clocks elsewhere. -/
def fill (Λ : Finset ℤ) (f : Λ → SiteData) : Counts × Bits :=
  (fun i => if h : i ∈ Λ then (f ⟨i,h⟩).1 else fun _ => 0,
    fun p => if h : p.1 ∈ Λ then (f ⟨p.1,h⟩).2 p.2 else false)

lemma fill_meas (Λ : Finset ℤ) : Measurable (fill Λ) := by
  refine Measurable.prodMk (Measurable.of_eval fun i => ?_) (Measurable.of_eval fun p => ?_)
  · by_cases h : i ∈ Λ
    · simp only [h, dite_true]; exact (measurable_pi_apply _).fst
    · simp only [h, dite_false]; exact measurable_const
  · by_cases h : p.1 ∈ Λ
    · simp only [h, dite_true]; exact (measurable_pi_apply _).comp (measurable_pi_apply _).snd
    · simp only [h, dite_false]; exact measurable_const

lemma fill_counts (Λ : Finset ℤ) (n : Counts) (b : Bits) :
    (fill Λ (siteData Λ n b)).1 = Competition.columns n Λ := by
  funext i
  by_cases h : i ∈ Λ <;> simp [fill, siteData, Competition.columns, h]

lemma fill_near {Λ : Finset ℤ} {y : ℤ} {r : ℝ} (hΛ : ∀ z, distance z y ≤ r → z ∈ Λ)
    (n : Counts) (b : Bits) (s : Time) :
    SameNear y r s n b (fill Λ (siteData Λ n b)).1 (fill Λ (siteData Λ n b)).2 := by
  intro z hz u _ g
  have h := hΛ z hz
  have hb : ∀ k, marks (fill Λ (siteData Λ n b)).2 (z,k) = marks b (z,k) := fun k => by
    simp [marks, fill, siteData, siteBits, h]
  rw [fill_counts, Competition.fires_columns n h u (marks b) g]
  simp only [fires, hb]

lemma confined_site {Λ : Finset ℤ} {y : ℤ} {r : ℝ} (hΛ : ∀ z, distance z y ≤ r → z ∈ Λ)
    {n : Counts} (hn : good n) (b : Bits) (s : Time) :
    limited .path y r n b s 0 = confinedRead y r s (fill Λ (siteData Λ n b)) := by
  rw [limited_near (fill_near hΛ n b s) 0]
  exact confined_eq (by rw [fill_counts]; exact Competition.columns_good hn Λ) _ y r s

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {M : Ω → Bits} {α : unitInterval}

lemma confined_meas (hm : MarkedClocks α P N M) (y : ℤ) (r : ℝ) (s : Time) :
    AEMeasurable (fun ω => limited .path y r (N ω) (M ω) s 0) P := by
  refine ⟨fun ω => confinedRead y r s (N ω, M ω),
    (confinedRead_meas y r s).comp (hm.1.1.prodMk hm.2.1), ?_⟩
  filter_upwards [search_event hm.1] with ω hω
  exact confined_eq hω.1 (M ω) y r s

/-- Differences of confined heights over disjoint sets of sites are independent. -/
lemma confined_indep (hm : MarkedClocks α P N M) {Λ Γ : Finset ℤ} (hd : Disjoint Λ Γ)
    {y y' z z' : ℤ} {r : ℝ} (s : Time)
    (h1 : ∀ i, distance i y ≤ r → i ∈ Λ) (h2 : ∀ i, distance i y' ≤ r → i ∈ Λ)
    (h3 : ∀ i, distance i z ≤ r → i ∈ Γ) (h4 : ∀ i, distance i z' ≤ r → i ∈ Γ) :
    IndepFun (fun ω => limited .path y r (N ω) (M ω) s 0 - limited .path y' r (N ω) (M ω) s 0)
      (fun ω => limited .path z r (N ω) (M ω) s 0 - limited .path z' r (N ω) (M ω) s 0) P := by
  have hms : ∀ i : ℤ, Measurable fun ω => (N ω i, siteBits (M ω) i) := fun i =>
    (hm.1.1.eval).prodMk ((siteBits_meas.comp hm.2.1).eval)
  have h := (site_inputs hm).indepFun_finset Λ Γ hd hms
  let R := fun (Δ : Finset ℤ) (a b : ℤ) (f : Δ → SiteData) =>
    confinedRead a r s (fill Δ f) - confinedRead b r s (fill Δ f)
  have mR : ∀ Δ a b, Measurable (R Δ a b) := fun Δ a b =>
    ((confinedRead_meas a r s).comp (fill_meas Δ)).sub
      ((confinedRead_meas b r s).comp (fill_meas Δ))
  refine (h.comp (mR Λ y y') (mR Γ z z')).congr ?_ ?_
  · filter_upwards [search_event hm.1] with ω hω
    rw [confined_site h1 hω.1, confined_site h2 hω.1]; rfl
  · filter_upwards [search_event hm.1] with ω hω
    rw [confined_site h3 hω.1, confined_site h4 hω.1]; rfl

end TetrominoDeposition.Cell.SquareBlocksProof
