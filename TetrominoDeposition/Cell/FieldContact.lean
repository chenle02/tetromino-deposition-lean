/-
Le Chen. Contact with a counted site as an event of the clock field. Book, Chapter 15
(E:fixed-contact).
-/
module

public import TetrominoDeposition.Cell.FieldLine
public import TetrominoDeposition.Cell.RedrawTarget
public import TetrominoDeposition.Cell.ScoreFieldLaw

@[expose] public section
noncomputable section

open Function Set Filter MeasureTheory

namespace TetrominoDeposition.Cell

open Graphical

namespace Competition

variable {n : Counts} {s t : Time} {Λ : Finset ℤ} {x : ClockField}

lemma fsplit.unique {p p' : List SKey × List SKey} (h : fsplit x Λ s t p)
    (h' : fsplit x Λ s t p') : p = p' := by
  have e := h.1.unique h'.1
  have f : ∀ {p}, fsplit x Λ s t p →
      (p.1 ++ p.2).filter (fun w => decide (s < tstamp x t w)) = p.1 := by
    intro p h
    rw [List.filter_append, List.filter_eq_self.2 fun w hw => decide_eq_true (h.2.1 w hw),
      List.filter_eq_nil_iff.2 fun w hw => by
        simpa using h.2.2 w hw, List.append_nil]
  have e₁ : p.1 = p'.1 := by rw [← f h, ← f h', e]
  refine Prod.ext e₁ ?_
  rw [e₁] at e
  exact List.append_cancel_left e

lemma fsplit_set (Λ : Finset ℤ) (s t : Time) (p : List SKey × List SKey) :
    MeasurableSet {x : ClockField | fsplit x Λ s t p} := by
  have e : {x : ClockField | fsplit x Λ s t p} = {x | listed x Λ t (p.1 ++ p.2)} ∩
      ((⋂ w : {w // w ∈ p.1}, {x | s < tstamp x t w.1}) ∩
        ⋂ w : {w // w ∈ p.2}, {x | tstamp x t w.1 ≤ s}) := by
    ext x
    simp only [fsplit, mem_ofPred_eq, mem_inter_iff, mem_iInter, Subtype.forall]
  rw [e]
  refine (listed_set Λ t _).inter ((MeasurableSet.iInter fun w => ?_).inter
    (MeasurableSet.iInter fun w => ?_))
  · exact measurableSet_lt measurable_const (tstamp_meas t w.1)
  · exact measurableSet_le (tstamp_meas t w.1) measurable_const

/-- The data of the line from the field of a large box: the board and the
cut, and the remaining scores at the times s and t on finitely many sites. -/
theorem field_data (hn : good n) (hst : s ≤ t) (B : Bits) (y : ℤ) (hy : 1 ≤ y) (a : ℤ)
    (S : Finset ℤ) :
    ∀ᶠ q : ℕ in atTop, ∃ p Vs Vt, fsplit (fieldOf n B) (Finset.Ico (-q : ℤ) (q+1)) s t p ∧
      listed (fieldOf n B) (Finset.Ico (-q : ℤ) (q+2)) s Vs ∧
      listed (fieldOf n B) (Finset.Ico (-q : ℤ) (q+2)) t Vt ∧
      score (ordinaryRun y ((a:ℝ) - 0*y) (sletters p.1)).original =
        IncrementSupply.joint n (marks B) t s y a ∧
      cutOf y a p.1 = IncrementSupply.cut n (marks B) t s y a ∧
      (∀ j ∈ S, ((sletters Vs).foldr readRow flat) j = IncrementSupply.rest n (marks B) s j) ∧
      ∀ j ∈ S, ((sletters Vt).foldr readRow flat) j = IncrementSupply.rest n (marks B) t j := by
  have hs : ∀ u : Time, ∀ᶠ q : ℕ in atTop, ∀ j ∈ S, ∃ V,
      listed (fieldOf n B) (Finset.Ico (-q : ℤ) (q+2)) u V ∧
        ((sletters V).foldr readRow flat) j = IncrementSupply.rest n (marks B) u j := fun u =>
    (eventually_all_finset S).2 fun j _ => field_rest hn B u j
  have ex : ∀ u : Time, ∀ q : ℕ, ∃ V, listed (fieldOf n B) (Finset.Ico (-q : ℤ) (q+2)) u V := by
    intro u q
    obtain ⟨K,hK,_⟩ := schedule_exists hn.1 0 u (Finset.Ico (-q : ℤ) (q+2))
    exact ⟨_,listed_of_schedule hn.1 B hK⟩
  filter_upwards [field_race hn hst B y hy a, hs s, hs t] with q ⟨p,hp,hj,hc⟩ h₁ h₂
  obtain ⟨Vs,hVs⟩ := ex s q
  obtain ⟨Vt,hVt⟩ := ex t q
  refine ⟨p,Vs,Vt,hp,hVs,hVt,hj,hc,fun j hj' => ?_,fun j hj' => ?_⟩
  · obtain ⟨V,hV,e⟩ := h₁ j hj'
    rw [hVs.unique hV]; exact e
  · obtain ⟨V,hV,e⟩ := h₂ j hj'
    rw [hVt.unique hV]; exact e

/-- Contact at the allowance h with the site i counted, read from three words
of a box: the letters after s, the letters up to s and the letters up to t. -/
def countedBox (y a i : ℤ) (h : ℝ) (A R T : List Letter) : Prop :=
  let J := score (ordinaryRun y ((a:ℝ) - 0*y) A).original
  let k := (ordinaryRun y ((a:ℝ) - 0*y) A).cut
  let ρ := R.foldr readRow flat
  let τ := T.foldr readRow flat
  let b := max (τ 0) (a + τ y)
  (((b - h : ℝ) : WithBot ℝ) ≤ J k + ((ρ k : ℝ) : WithBot ℝ) ∧
    ((b - h : ℝ) : WithBot ℝ) ≤ J (k+1) + ((ρ (k+1) : ℝ) : WithBot ℝ)) ∧
  ((b - h : ℝ) : WithBot ℝ) ≤ J i + ((ρ i : ℝ) : WithBot ℝ)

/-- The same on the field, for all large boxes. -/
def countedField (t s : Time) (y a i : ℤ) (h : ℝ) : Set ClockField :=
  {x | ∀ᶠ q : ℕ in atTop, ∃ p Vs Vt, fsplit x (Finset.Ico (-q : ℤ) (q+1)) s t p ∧
    listed x (Finset.Ico (-q : ℤ) (q+2)) s Vs ∧ listed x (Finset.Ico (-q : ℤ) (q+2)) t Vt ∧
    countedBox y a i h (sletters p.1) (sletters Vs) (sletters Vt)}

lemma countedField_meas (t s : Time) (y a i : ℤ) (h : ℝ) :
    MeasurableSet (countedField t s y a i h) := by
  have e : countedField t s y a i h = ⋃ q₀ : ℕ, ⋂ q : {q : ℕ // q₀ ≤ q},
      ⋃ p : List SKey × List SKey, ⋃ Vs : List SKey, ⋃ Vt : List SKey,
        ({x | fsplit x (Finset.Ico (-(q.1:ℤ)) (q.1+1)) s t p} ∩
          {x | listed x (Finset.Ico (-(q.1:ℤ)) (q.1+2)) s Vs} ∩
          {x | listed x (Finset.Ico (-(q.1:ℤ)) (q.1+2)) t Vt}) ∩
        {_x | countedBox y a i h (sletters p.1) (sletters Vs) (sletters Vt)} := by
    ext x
    simp only [countedField, mem_ofPred_eq, eventually_atTop, mem_iUnion, mem_iInter,
      mem_inter_iff, Subtype.forall, and_assoc]
  rw [e]
  exact MeasurableSet.iUnion fun _ => MeasurableSet.iInter fun q =>
    MeasurableSet.iUnion fun p => MeasurableSet.iUnion fun Vs => MeasurableSet.iUnion fun Vt =>
      (((fsplit_set _ s t p).inter (listed_set _ s Vs)).inter (listed_set _ t Vt)).inter
        (MeasurableSet.const _)

open IncrementSupply in
/-- On good clocks, contact with the site i counted is an event of the field. -/
theorem counted_field (hn : good n) (hst : s ≤ t) (B : Bits) (y : ℤ) (hy : 1 ≤ y) (a i : ℤ)
    (h : ℝ) :
    (Contact n (marks B) t s y a h ∧ ((best n (marks B) t y a - h : ℝ) : WithBot ℝ) ≤
      total n (marks B) t s y a i) ↔ fieldOf n B ∈ countedField t s y a i h := by
  obtain ⟨k,hk⟩ : ∃ k, k = cut n (marks B) t s y a := ⟨_,rfl⟩
  have ev := field_data hn hst B y hy a {k,k+1,i,0,y}
  have key : ∀ (_q : ℕ) (p : List SKey × List SKey) (Vs Vt : List SKey),
      score (ordinaryRun y ((a:ℝ) - 0*y) (sletters p.1)).original = joint n (marks B) t s y a →
      cutOf y a p.1 = cut n (marks B) t s y a →
      (∀ j ∈ ({k,k+1,i,0,y} : Finset ℤ),
        ((sletters Vs).foldr readRow flat) j = rest n (marks B) s j) →
      (∀ j ∈ ({k,k+1,i,0,y} : Finset ℤ),
        ((sletters Vt).foldr readRow flat) j = rest n (marks B) t j) →
      (countedBox y a i h (sletters p.1) (sletters Vs) (sletters Vt) ↔
        (Contact n (marks B) t s y a h ∧ ((best n (marks B) t y a - h : ℝ) : WithBot ℝ) ≤
          total n (marks B) t s y a i)) := by
    intro _ p Vs Vt hj hc hs ht
    have hc' : (ordinaryRun y ((a:ℝ) - 0*y) (sletters p.1)).cut = k := by rw [hk, ← hc]; rfl
    have hb : max (((sletters Vt).foldr readRow flat) 0) (a + ((sletters Vt).foldr readRow flat) y) =
        best n (marks B) t y a := by
      rw [ht 0 (by simp), ht y (by simp)]; rfl
    simp only [countedBox, Contact, total, hj, hc', hb, hs k (by simp), hs (k+1) (by simp),
      hs i (by simp), ← hk]
  constructor
  · intro hC
    filter_upwards [ev] with q ⟨p,Vs,Vt,hp,hVs,hVt,hj,hc,hs,ht⟩
    exact ⟨p,Vs,Vt,hp,hVs,hVt,(key q p Vs Vt hj hc hs ht).2 hC⟩
  · intro hx
    obtain ⟨q,⟨p,Vs,Vt,hp,hVs,hVt,hj,hc,hs,ht⟩,⟨p',Vs',Vt',hp',hVs',hVt',hQ⟩⟩ :=
      (ev.and hx).exists
    rw [← hp.unique hp', ← hVs.unique hVs', ← hVt.unique hVt'] at hQ
    exact (key q p Vs Vt hj hc hs ht).1 hQ

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {N : Ω → Counts} {M : Ω → Bits} {α : unitInterval}

/-- The counted contact of `RedrawTarget` is almost surely an event of the field. -/
theorem counted_ae (hc : MarkedClocks α μ N M) (hst : s ≤ t) (y : ℤ) (hy : 1 ≤ y) (a i : ℤ)
    (h : ℝ) :
    Redraw.counted N M t s y a i h =ᵐ[μ]
      {w | fieldOf (N w) (M w) ∈ countedField t s y a i h} := by
  filter_upwards [search_event hc.1] with w hw
  exact counted_field hw.1 hst (M w) y hy a i h

end Competition

end TetrominoDeposition.Cell
