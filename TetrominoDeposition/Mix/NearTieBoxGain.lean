/-
Le Chen. L:mix-n-g02 in one box: a good change of colour and
the launches of the extra row gain one sticky unit, so the good changes are paid for by the
gain. Book, Chapter 19.
-/
module

public import TetrominoDeposition.Mix.NearTieGain
public import TetrominoDeposition.Mix.NearTiePay

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal

namespace TetrominoDeposition.Mix

open Graphical
open Cell Cell.IncrementPrices Cell.Competition

namespace NearTie

open scoped Classical

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Bits} {α : unitInterval} {κ b g : ℝ} {r t Δ : Time} {y : ℤ} {q : ℕ}
  {ω : Ω}

lemma stream_congr {n n' : Counts} {B B' : Bits} {i : ℤ} (e : Bool) (h : n i = n' i)
    (hB : ∀ k, B (i,k) = B' (i,k)) : stream e n B i = stream e n' B' i := by
  funext v
  simp only [stream, splitAt, h, hB]

omit [MeasurableSpace Ω] in
/-- The box rows give the streams of the sites of the box. -/
lemma fill_field {p : Tag} (hp : p.1 ∈ Finset.Icc (-q : ℤ) q) :
    fieldOf (fill (boxRows N B q ω)).1 (fill (boxRows N B q ω)).2 p = fieldOf (N ω) (B ω) p :=
  stream_congr p.2 (fill_count hp) fun _ => fill_mark hp

omit [MeasurableSpace Ω] in
/-- The ordinary letters of the launches of all rows. -/
lemma tag_letters (B : Bits) (c : ℤ) (D : List Key) : keepOrdinary (D.map (tag c B)) =
    letters B (D.filter fun z => decide (z.1 < c)) := by
  induction D with
  | nil => rfl
  | cons z D ih =>
    by_cases h : z.1 < c
    · rw [List.filter_cons_of_pos (by simpa using h)]
      simp only [Competition.letters, List.map_cons] at ih ⊢
      rw [← ih]
      simp only [keepOrdinary, tag, h, ite_true, List.filterMap_cons, Option.map_some]
    · rw [List.filter_cons_of_neg (by simpa using h), ← ih]
      simp only [keepOrdinary, List.map_cons, tag, h, ite_false, List.filterMap_cons,
        Option.map_none]

omit [MeasurableSpace Ω] in
/-- A good change and the launches of the extra row that pay gain one sticky unit. -/
theorem gain_of_change (hn : regular (N ω)) (hy : 1 ≤ y) (hα : 0 < (α : ℝ))
    (hx : boxRows N B q ω ∈ changeSet q y b (1/√(α:ℝ)) r t)
    (hf : boxRows N B q ω ∉ failSet α Δ q y b (1/√(α:ℝ)) r t)
    (hp : pays α (Δ/2) t (changeTime q y b (1/√(α:ℝ)) r t (boxRows N B q ω),
      rowPairs N B ((q:ℤ)+1) ω)) :
    1/√(α:ℝ) ≤ packetGain y b t q (N ω) (B ω) := by
  obtain ⟨p,ht⟩ := hx
  have hf : ¬ failRead α Δ (Finset.Icc (-q : ℤ) q)
      (oldCut y b (letters (fill (boxRows N B q ω)).2 p.1))
      (without (fill (boxRows N B q ω)).1 (fill (boxRows N B q ω)).2 t p.2.1) :=
    fun h => hf ⟨p,ht,h⟩
  rw [changeTime_eq ht] at hp
  obtain ⟨hU,hz,hV⟩ := ht.sites
  obtain ⟨g0,eU0,es⟩ := ht.congr (n':=N ω) (B':=B ω) (fun i hi => fill_count hi)
    (fun k hk => fill_mark hk)
  rw [es] at hp
  have hzt := ((g0.1.1 p.2.1).1 (List.mem_append_right _ List.mem_cons_self)).2.2
  obtain ⟨-,hts⟩ := streamKey_spec hn (B ω) hzt
  obtain ⟨hbz,-⟩ := g0.2.1.1.contact hy
  have hbz : B ω p.2.1 = true := hbz
  have hf' : ¬ failRead α Δ (Finset.Icc (-q : ℤ) q) (oldCut y b (letters (B ω) p.1))
      (removeAt (p.2.1.1,true) (stamp (N ω) t p.2.1) (fieldOf (N ω) (B ω)),
        stamp (N ω) t p.2.1) := by
    intro h
    refine hf ?_
    rw [eU0, without, es]
    refine (failRead_congr (fun p' hp' => ?_) _).2 h
    funext v
    simp only [removeAt, fill_field hp']
  obtain ⟨J,hJ,eJ⟩ := supplied_tag hn (B ω) (-q : ℤ) (2*q+2) t
  let c : ℤ := -q + ((2*q+2 : ℕ):ℤ) - 1
  have ec : c = (q:ℤ)+1 := by simp only [c]; push_cast; ring
  have hsch : schedule (N ω) (Finset.Icc (-q : ℤ) q) 0 t
      (J.filter fun z => decide (z.1 < c)) := by
    refine ⟨fun z => ?_,hJ.2.filter _⟩
    rw [List.mem_filter, hJ.1, decide_eq_true_eq, ec, Finset.mem_Ico, Finset.mem_Icc]
    push_cast
    constructor
    · rintro ⟨⟨h₁,h₂⟩,h₃⟩; exact ⟨⟨h₁.1,by omega⟩,h₂⟩
    · rintro ⟨h₁,h₂⟩; exact ⟨⟨⟨h₁.1,by omega⟩,h₂⟩,by omega⟩
  obtain ⟨U,W,rfl,eU,eW⟩ := List.filter_eq_append_iff.1 (hsch.unique g0.1)
  obtain ⟨W₁,V,rfl,hW₁,hzc,eV⟩ := List.filter_eq_cons_iff.1 eW
  have hzc' : p.2.1.1 < c := of_decide_eq_true hzc
  have eW₁ : W₁.filter (fun z => decide (z.1 < c)) = [] :=
    List.filter_eq_nil_iff.2 fun z hz => hW₁ z hz
  have e₁ : keepOrdinary ((U ++ W₁).map (tag c (B ω))) = letters (B ω) p.1 := by
    rw [tag_letters, List.filter_append, eU, eW₁, List.append_nil]
  have e₂ : keepOrdinary (V.map (tag c (B ω))) = letters (B ω) p.2.2 := by rw [tag_letters, eV]
  rw [← List.append_assoc] at hJ eJ
  -- the stream launches
  let x := fieldOf (N ω) (B ω)
  have hrd : readable x t := field_readable hn (B ω) t
  have hl := listed_of_schedule hn (B ω) hJ
  rw [List.map_append, List.map_cons] at hl
  let w₀ := streamKey (N ω) (B ω) t p.2.1
  have ew₀ : w₀.1 = (p.2.1.1,true) := Prod.ext rfl hbz
  have hcm : c ∈ Finset.Ico (-q : ℤ) (-q + ((2*q+2 : ℕ):ℤ)) := by
    rw [ec, Finset.mem_Ico]; push_cast; omega
  obtain ⟨j,hj⟩ := hp
  rw [← ec] at hj
  obtain ⟨⟨j1,j2⟩,j3⟩ := (paysAt_iff hn c j).1 hj
  have j1 : j < x (c,true) (stamp (N ω) t p.2.1) := j1
  have j2 : x (c,true) (stamp (N ω) t p.2.1 - Δ/2) ≤ j := j2
  have hjt : j < x (c,true) t := j1.trans_le (hrd.1 _ (arrival_horizon _ _ _ _))
  have eu : launchAt t (rowPairs N B c ω true) j = tstamp x t ((c,true),j) := by
    unfold launchAt; rfl
  have hlt : tstamp x t ((c,true),j) ≤ tstamp x t w₀ := by
    rw [show tstamp x t w₀ = stamp (N ω) t p.2.1 from hts]
    exact (hrd.2 ((c,true),j) hjt _).2 j1
  have hmem : ((c,true),j) ∈ V.map (streamKey (N ω) (B ω) t) := by
    rcases List.mem_append.1 ((hl.1 ((c,true),j)).2 ⟨hcm,hjt⟩) with m|m
    · exact absurd hlt (not_le.mpr ((List.pairwise_append.1 hl.2).2.2 _ m _ List.mem_cons_self))
    · refine (List.mem_cons.1 m).resolve_left fun e => ?_
      have := congrArg (fun w : SKey => w.1.1) e
      exact hzc'.ne' this
  obtain ⟨k₁,hk₁,ek₁⟩ := List.mem_map.1 hmem
  obtain ⟨V₁,V₂,rfl⟩ := List.append_of_mem hk₁
  have ev : (V₁ ++ k₁::V₂).map (streamKey (N ω) (B ω) t) = V₁.map (streamKey (N ω) (B ω) t) ++
      ((c,true),j) :: V₂.map (streamKey (N ω) (B ω) t) := by
    rw [List.map_append, List.map_cons, ek₁]
  rw [ev] at hl
  obtain ⟨n1,n2,n3⟩ := g0.2.1.1.near hy
  obtain ⟨clean,big⟩ := window_gain (α := α) (Δ := Δ) (Λ := Finset.Icc (-q : ℤ) q) (c := c)
    (k := oldCut y b (letters (B ω) p.1)) hrd (field_steady hn (B ω)) hα
    (fun i => by
      rw [ec, Finset.mem_Icc, Finset.mem_Ico]; push_cast; omega) hcm hl hzc' hbz
    (by
      change ¬ failRead _ _ _ _ (removeAt w₀.1 (tstamp x t w₀) x,tstamp x t w₀)
      rw [ew₀, show tstamp x t w₀ = stamp (N ω) t p.2.1 from hts]
      exact hf')
    (by
      change tstamp x t w₀ - Δ/2 < _
      rw [show tstamp x t w₀ = stamp (N ω) t p.2.1 from hts]
      exact not_le.mp fun h => ((hrd.2 ((c,true),j) hjt _).1 h).not_ge j2)
    (by
      change level α ((tstamp x t w₀ : ℝ) - _) ≤ ((x (c,true) (tstamp x t w₀) : ℝ) - _) +
        ((x (c,false) (tstamp x t w₀) : ℝ) - _)
      rw [show tstamp x t w₀ = stamp (N ω) t p.2.1 from hts, ← eu]
      exact j3) n2
  have etag (D : List Key) : (D.map (streamKey (N ω) (B ω) t)).map (tagged c) =
      D.map (tag c (B ω)) := by
    rw [List.map_map]; rfl
  rw [etag] at big
  have ek : tag c (B ω) k₁ = (none,true) := by
    change tagged c (streamKey (N ω) (B ω) t k₁) = _
    rw [ek₁]; simp [tagged]
  have hv : (V₁ ++ k₁::V₂).map (tag c (B ω)) =
      V₁.map (tag c (B ω)) ++ (none,true)::V₂.map (tag c (B ω)) := by
    rw [List.map_append, List.map_cons, ek]
  have hch : changes y b (keepOrdinary ((U ++ W₁).map (tag c (B ω)))) (p.2.1.1,B ω p.2.1)
      (keepOrdinary (V₁.map (tag c (B ω)) ++ (none,true)::V₂.map (tag c (B ω)))) := by
    rw [← hv, e₁, e₂]; exact g0.2.1.1
  have hcalm : calm (newCut y b (keepOrdinary ((U ++ W₁).map (tag c (B ω))))
      (p.2.1.1,B ω p.2.1)) (V₁.map (tag c (B ω))) := by
    rw [e₁]
    intro w hw he
    obtain ⟨k',hk',rfl⟩ := List.mem_map.1 hw
    have hB : B ω k' = true := he
    have h2 := clean _ (List.mem_map.2 ⟨k',hk',rfl⟩) hB
    by_cases hkc : k'.1 < c
    · have h3 : ¬ |k'.1 - oldCut y b (letters (B ω) p.1)| ≤ 4 := h2 hkc
      simp only [tag, hkc, ite_true, ne_eq, Option.some.injEq]
      rw [abs_le] at h3 n3
      constructor <;> intro e <;> exact h3 (by omega)
    · simp [tag, hkc]
  have key := hch.gain hy hcalm
  have eO : keepOrdinary ((U ++ W₁).map (tag c (B ω)) ++ (some p.2.1.1,B ω p.2.1) ::
      (V₁.map (tag c (B ω)) ++ (none,true)::V₂.map (tag c (B ω)))) =
      letters (B ω) p.1 ++ (p.2.1.1,B ω p.2.1)::letters (B ω) p.2.2 := by
    rw [keep_middle _ _ (p.2.1.1,B ω p.2.1), ← hv, e₁, e₂]
  have eP : packet t q (N ω) (B ω) = (U ++ W₁).map (tag c (B ω)) ++ (some p.2.1.1,B ω p.2.1) ::
      (V₁.map (tag c (B ω)) ++ (none,true)::V₂.map (tag c (B ω))) := by
    have ez : tag c (B ω) p.2.1 = (some p.2.1.1,B ω p.2.1) := by
      simp only [tag, hzc', ite_true]
    refine eJ.trans ?_
    change List.map (tag c (B ω)) _ = _
    rw [List.map_append, List.map_cons, hv, ez]
  dsimp only at key
  rw [← eP] at key
  refine le_trans ?_ key
  rw [eP, eO, ← hv, e₁, e₂]
  have near := g0.2.1.2
  have hd : 2/√(α:ℝ) = 1/√(α:ℝ) + 1/√(α:ℝ) := by ring
  rw [hd] at big
  linarith

/-- The good changes in one box are paid for by the gain and the exits. -/
theorem good_change_box (h : MarkedClocks α P N B) (hα : 0 < (α : ℝ)) (hκ : 0 < κ) (hκ1 : κ < 1/4)
    (hΔ : (α : ℝ) * Δ = κ) (hy : 1 ≤ y) (hr : Δ ≤ r) (b : ℝ) (q : ℕ) :
    payRate κ * P.real {ω | boxRows N B q ω ∈ changeSet q y b (1/√(α:ℝ)) r t \
        failSet α Δ q y b (1/√(α:ℝ)) r t} ≤
      √(α:ℝ) * (∫ ω, safeGain y 0 b t q (N ω) (B ω) ∂P) + P.real (someExit y 0 t N B q) := by
  have hq : 0 < √(α:ℝ) := Real.sqrt_pos.mpr hα
  have key := near_pay_box (b := b) (δ := 1/√(α:ℝ)) (Δ := Δ/2) h hα hκ hκ1
    (by push_cast; linarith) hy (by positivity) q
    ((changeSet_meas q y b (1/√(α:ℝ)) r t).diff (failSet_meas α Δ q y b (1/√(α:ℝ)) r t))
    (changeTime_meas q y b (1/√(α:ℝ)) r t)
    (fun x hx => ⟨(half_le_self bot_le).trans (hr.trans (changeTime_late hx.1).1.le),
      (changeTime_late hx.1).2⟩)
    (by
      filter_upwards [(depth_and_good h.1).2] with ω hω hx hp
      exact gain_of_change hω.1 hy hα hx.1 hx.2 hp)
  have := mul_le_mul_of_nonneg_left key hq.le
  rw [mul_add, ← mul_assoc, ← mul_assoc √(α:ℝ), mul_one_div_cancel hq.ne', one_mul,
    one_mul] at this
  exact this

end NearTie

end TetrominoDeposition.Mix
