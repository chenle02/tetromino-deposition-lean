/-
Le Chen. Site redraw proof, the counted sites read from a field: in each large box the words
decide which sites are counted, and for the clocks the answer no longer changes when the box
grows. That is a measurable property, so it passes to a redrawn field. Book, Chapter 15.
-/
module

public import TetrominoDeposition.Cell.SiteRedrawPassage
public import TetrominoDeposition.Cell.ReplayRedraw

@[expose] public section
noncomputable section

open Function Set Filter MeasureTheory

namespace TetrominoDeposition.Cell

open Graphical

namespace Competition

variable {n : Counts} {s t : Time} {x : ClockField} {y i : ℤ} {h : ℝ} {q : ℕ}

/-- The sites of the box of size q. -/
def wideBox (q : ℕ) : Finset ℤ := Finset.Ico (-q : ℤ) (q+2)

/-- In the box of size q, a path from y at time t reaches i at time s and earns, with
the remaining score there, at least the best score less h. -/
def siteWord (x : ClockField) (s t : Time) (y : ℤ) (h : ℝ) (q : ℕ) (i : ℤ) : Prop :=
  ∃ U Vs Vt : List SKey, listed (restart (fun _ => s) x) (wideBox q) (t-s) U ∧
    listed x (wideBox q) s Vs ∧ listed x (wideBox q) t Vt ∧
    ∃ c : ℤ, Walk (sletters U) y i c ∧
      (sletters Vt).foldr readRow flat y - h ≤ (c:ℝ) + (sletters Vs).foldr readRow flat i

lemma siteWord_set (s t : Time) (y : ℤ) (h : ℝ) (q : ℕ) (i : ℤ) :
    MeasurableSet {x : ClockField | siteWord x s t y h q i} := by
  have e : {x : ClockField | siteWord x s t y h q i} = ⋃ U : List SKey, ⋃ Vs : List SKey,
      ⋃ Vt : List SKey, ((restart (fun _ => s) ⁻¹' {x | listed x (wideBox q) (t-s) U} ∩
        {x | listed x (wideBox q) s Vs}) ∩ {x | listed x (wideBox q) t Vt}) ∩
        {_x | ∃ c : ℤ, Walk (sletters U) y i c ∧ (sletters Vt).foldr readRow flat y - h ≤
          (c:ℝ) + (sletters Vs).foldr readRow flat i} := by
    ext x
    simp only [siteWord, mem_ofPred_eq, mem_iUnion, mem_inter_iff, mem_preimage, and_assoc]
  rw [e]
  exact MeasurableSet.iUnion fun U => MeasurableSet.iUnion fun Vs => MeasurableSet.iUnion fun Vt =>
    (((restart_meas _ (listed_set _ (t-s) U)).inter (listed_set _ s Vs)).inter
      (listed_set _ t Vt)).inter (MeasurableSet.const _)

/-- The counted sites of a field. -/
def siteSet (x : ClockField) (s t : Time) (y : ℤ) (h : ℝ) : Set ℤ :=
  {i | ∀ᶠ q : ℕ in atTop, siteWord x s t y h q i}

/-- The answer does not change in large boxes, at all sites together. -/
def settled (x : ClockField) (s t : Time) (y : ℤ) (h : ℝ) : Prop :=
  ∃ q₀ : ℕ, ∀ q, q₀ ≤ q → ∀ i, siteWord x s t y h q i ↔ siteWord x s t y h q₀ i

lemma siteSet_set (s t : Time) (y : ℤ) (h : ℝ) (i : ℤ) :
    MeasurableSet {x : ClockField | i ∈ siteSet x s t y h} := by
  have e : {x : ClockField | i ∈ siteSet x s t y h} =
      ⋃ q₀ : ℕ, ⋂ q : ℕ, ⋂ _ : q₀ ≤ q, {x | siteWord x s t y h q i} := by
    ext x
    simp only [siteSet, mem_ofPred_eq, eventually_atTop, mem_iUnion, mem_iInter]
  rw [e]
  exact MeasurableSet.iUnion fun q₀ => MeasurableSet.iInter fun q =>
    MeasurableSet.iInter fun _ => siteWord_set s t y h q i

lemma settled_set (s t : Time) (y : ℤ) (h : ℝ) :
    MeasurableSet {x : ClockField | settled x s t y h} := by
  have e : {x : ClockField | settled x s t y h} = ⋃ q₀ : ℕ, ⋂ q : ℕ, ⋂ _ : q₀ ≤ q, ⋂ i : ℤ,
      {x | siteWord x s t y h q i ↔ siteWord x s t y h q₀ i} := by
    ext x
    simp only [settled, mem_ofPred_eq, mem_iUnion, mem_iInter]
  rw [e]
  exact MeasurableSet.iUnion fun q₀ => MeasurableSet.iInter fun q =>
    MeasurableSet.iInter fun _ => MeasurableSet.iInter fun i =>
      (siteWord_set s t y h q i).iff (siteWord_set s t y h q₀ i)

/-- Every large box shows exactly the counted sites of a settled field. -/
lemma settled.word (hx : settled x s t y h) :
    ∀ᶠ q : ℕ in atTop, ∀ i, siteWord x s t y h q i ↔ i ∈ siteSet x s t y h := by
  obtain ⟨q₀,hq₀⟩ := hx
  filter_upwards [eventually_ge_atTop q₀] with q hq i
  constructor
  · intro g
    filter_upwards [eventually_ge_atTop q₀] with q' hq'
    exact (hq₀ q' hq' i).2 ((hq₀ q hq i).1 g)
  · intro g
    obtain ⟨q',g',hq'⟩ := (g.and (eventually_ge_atTop q₀)).exists
    exact (hq₀ q hq i).2 ((hq₀ q' hq' i).1 g')

/-- For the clocks, every large box shows exactly the counted sites of the line. -/
theorem field_sites (hn : good n) (hst : s ≤ t) (B : Bits) (y : ℤ) (h : ℝ) :
    ∀ᶠ q : ℕ in atTop, ∀ i, siteWord (fieldOf n B) s t y h q i ↔
      i ∈ FixedCount.sites n (marks B) t s y h := by
  obtain ⟨Λ₁,h₁⟩ := eventually_atTop.1 ((walk_passage hn hst y).and (sites_walk hn hst y))
  have fin := starts_finite (b := marks B) (y := y) hn hst
  filter_upwards [box_large Λ₁, field_rest hn B t y,
    fin.eventually_all.2 fun i _ => field_rest hn B s i] with q hq ht hs i
  obtain ⟨J,hJ,-⟩ := schedule_exists hn.1 s t (wideBox q)
  obtain ⟨L,hL,eL⟩ := schedule_elapsed hn.1 hst B hJ
  have hU := field_restart hn.1 B s hL
  obtain ⟨w₁,w₂⟩ := h₁ (wideBox q) hq
  have eU : sletters (L.map (streamKey (elapsed s n) (bitsFrom s n B) (t-s))) = letters B J := by
    rw [sletters_key]
    exact eL
  obtain ⟨Vt,hVt,et⟩ := ht
  rw [w₂ B J hJ i h]
  have start : ∀ c : ℤ, Walk (letters B J) y i c → passage n (marks B) s t i y ≠ ⊥ := by
    intro c w e
    have := (w₁ B J hJ i).1 c w
    simp [e] at this
  constructor
  · rintro ⟨U,Vs,Vt',hU',hVs,hVt',c,w,hc⟩
    rw [hU'.unique hU, eU] at w
    obtain ⟨V,hV,e⟩ := hs i (start c w)
    refine ⟨c,w,?_⟩
    rw [hVs.unique hV, hVt'.unique hVt, e, et] at hc
    exact hc
  · rintro ⟨c,w,hc⟩
    obtain ⟨V,hV,e⟩ := hs i (start c w)
    refine ⟨_,V,Vt,hU,hV,hVt,c,by rw [eU]; exact w,?_⟩
    rw [e, et]
    exact hc

lemma field_settled (hn : good n) (hst : s ≤ t) (B : Bits) (y : ℤ) (h : ℝ) :
    settled (fieldOf n B) s t y h := by
  obtain ⟨q₀,hq₀⟩ := eventually_atTop.1 (field_sites hn hst B y h)
  exact ⟨q₀,fun q hq i => (hq₀ q hq i).trans (hq₀ q₀ le_rfl i).symm⟩

lemma field_siteSet (hn : good n) (hst : s ≤ t) (B : Bits) (y : ℤ) (h : ℝ) :
    siteSet (fieldOf n B) s t y h = FixedCount.sites n (marks B) t s y h := by
  ext i
  obtain ⟨q,h₁,h₂⟩ := ((field_settled hn hst B y h).word.and (field_sites hn hst B y h)).exists
  rw [← h₁ i, h₂ i]

end Competition

end TetrominoDeposition.Cell
