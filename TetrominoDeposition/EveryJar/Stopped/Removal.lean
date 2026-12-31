/-
Le Chen. T:line-variance (c), L:jar-law, Steps 3 and 4. Only candidates near zero can be
eligible. One forward search bounds them for every mask, so large boxes give the same
decisions. Book, Chapter 13.
-/
module

public import TetrominoDeposition.EveryJar.Stopped.Decisions

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.EveryJar

open Graphical Cell Cell.Retention Ancestry

variable {X : JarHistory} {T : Time} {J A D : List Slot} {z : Slot}
  {Λ Λ' : Finset ℤ} {x : TrialField} {δ : unitInterval}

/-- The decisions with the whole mask as the state, starting from the fair bits. An ineligible
candidate changes nothing. -/
def jarWalk (δ : unitInterval) (T : Time) (X : JarHistory) (x : TrialField) :
    List Slot → Bits × ℝ → Bits × ℝ
  | [], s => s
  | z :: D, s =>
    let e := jarSlot T X s.1 z && decide (s.2 < 2)
    let a := keepMask x z || (e && extraMask x z)
    jarWalk δ T X x D
      (update s.1 z a, if e then s.2 * (if a then 1 + (δ : ℝ) else 1 - δ) else s.2)

lemma jarWalk_filter (p : Slot → Bool) (hd : D.Nodup) (s : Bits × ℝ)
    (hs : ∀ i ∈ D, s.1 i = keepMask x i)
    (hp : ∀ K, ∀ i ∈ D, jarSlot T X K i = true → p i = true) :
    jarWalk δ T X x D s = jarWalk δ T X x (D.filter p) s := by
  induction D generalizing s with
  | nil => rfl
  | cons z D ih =>
    obtain ⟨hz, hd⟩ := List.nodup_cons.mp hd
    have hn (a : Bool) : ∀ i ∈ D, update s.1 z a i = keepMask x i := fun i hi => by
      rw [update_of_ne (ne_of_mem_of_not_mem hi hz)]
      exact hs i (List.mem_cons_of_mem _ hi)
    have hp' := fun K i hi => hp K i (List.mem_cons_of_mem _ hi)
    cases hc : p z with
    | true =>
      rw [List.filter_cons_of_pos hc, jarWalk, jarWalk]
      exact ih hd _ (hn _) hp'
    | false =>
      have he : jarSlot T X s.1 z = false := by
        by_contra h
        have := hp s.1 z List.mem_cons_self (by simpa using h)
        simp [hc] at this
      rw [List.filter_cons_of_neg (by simp [hc]), jarWalk]
      have hu : update s.1 z (keepMask x z) = s.1 := by
        rw [← hs z List.mem_cons_self, update_eq_self]
      simpa [he, hu] using ih hd s (fun i hi => hs i (List.mem_cons_of_mem _ hi)) hp'

lemma write_snoc (hz : z ∉ A) (K : Bits) (l : List Bool) (hl : l.length = A.length) (a : Bool) :
    writeMask (A ++ [z]) K (l ++ [a]) = update (writeMask A K l) z a := by
  induction A generalizing K l with
  | nil =>
    obtain rfl := List.length_eq_zero_iff.mp hl
    rfl
  | cons j A ih =>
    cases l with
    | nil => simp at hl
    | cons b l =>
      rw [List.cons_append, List.cons_append, writeMask, writeMask]
      exact ih (fun h => hz (List.mem_cons_of_mem _ h)) _ l (Nat.succ.inj hl)

lemma jarWalk_run (h : chronology Λ 0 T X.1 J) (hX : good X.1) (hJ : J = A ++ D) (y : State)
    (hy : y.past.length = A.length) :
    let o := run (δ : ℝ) true (D.map (jarRule T X J (exteriorMask J (keepMask x)))) y (D.map x)
    jarWalk δ T X x D (writeMask A (keepMask x) y.past.reverse, y.density) =
      (writeMask J (keepMask x) o.past.reverse, o.density) := by
  induction D generalizing A y with
  | nil =>
    intro o
    simp only [List.append_nil] at hJ
    subst hJ
    rfl
  | cons z D ih =>
    let K := exteriorMask J (keepMask x)
    let e := jarRule T X J K z
    let M := writeMask A (keepMask x) y.past.reverse
    have hd : (A ++ z :: D).Nodup := hJ ▸ h.distinct
    have hz : z ∉ A := fun ha => (List.nodup_append.mp hd).2.2 z ha z List.mem_cons_self rfl
    have hl : y.past.reverse.length = A.length := by rw [List.length_reverse, hy]
    have hr : e y.past = jarSlot T X M z := by
      have := jarRule_eq (K := K) (L := M) h hX hJ (fun i hi => by
        have hi' : i ∉ A := fun ha => hi (by simp [hJ, ha])
        simp [M, write_out hi', K, exteriorMask, hi])
      rwa [write_in (List.nodup_append.mp hd).1 _ _ hl, List.reverse_reverse] at this
    let a := (x z).1 || (true && active e y && (x z).2)
    let y' := advance (δ : ℝ) e y a
    have hp : y'.past.reverse = y.past.reverse ++ [a] := by simp [y', advance]
    have hi := ih (A := A ++ [z]) (by simp [hJ]) y' (by simp [y', advance, hy])
    rw [hp, write_snoc hz _ _ hl] at hi
    have hs : (update M z a, y'.density) =
        (let e := jarSlot T X M z && decide (y.density < 2)
         let a := keepMask x z || (e && extraMask x z)
         (update M z a, if e then y.density * (if a then 1 + (δ : ℝ) else 1 - δ)
           else y.density)) := by
      simp only [y', a, advance, active, hr, Bool.true_and, keepMask, extraMask]
      congr!
    rw [hs] at hi
    exact hi

/-- The changed bits and the stop are the end of the walk. -/
lemma jarWalk_changed (h : chronology Λ 0 T X.1 J) (hX : good X.1) (δ : unitInterval)
    (x : TrialField) :
    jarWalk δ T X x J (keepMask x, 1) =
      (jarChanged δ T X J x, (jarDecision δ T X J x).density) := by
  have hw := jarWalk_run (x := x) (δ := δ) h hX (A := []) (D := J) rfl initial rfl
  refine hw.trans (Prod.ext ?_ rfl)
  funext i
  let l := (jarDecision δ T X J x).past.reverse
  have hl : l.length = J.length := by
    simpa only [List.length_map] using respects_len (jarDecision_path δ T X J x).1
  change writeMask J (keepMask x) l i = writeMask J (exteriorMask J (keepMask x)) l i
  by_cases hi : i ∈ J
  · exact List.map_inj_left.mp
      ((write_in h.distinct _ l hl).trans (write_in h.distinct _ l hl).symm) i hi
  · rw [write_out hi, write_out hi]
    simp [exteriorMask, hi]

lemma chronology_filter (h : chronology Λ' 0 T X.1 J) (hs : Λ ⊆ Λ') :
    chronology Λ 0 T X.1 (J.filter fun z => decide (z.1 ∈ Λ)) := by
  refine ⟨fun z => ?_, h.2.filter _⟩
  rw [List.mem_filter, h.1 z, decide_eq_true_eq]
  exact ⟨fun q => ⟨q.2, q.1.2⟩, fun q => ⟨⟨hs q.1, q.2⟩, q.1⟩⟩

lemma changed_larger (hX : good X.1) (hs : Λ ⊆ Λ')
    (hp : ∀ K z, jarSlot T X K z = true → z.1 ∈ Λ) (δ : unitInterval) (x : TrialField) :
    jarChanged δ T X (readBox Λ' 0 T X.1) x = jarChanged δ T X (readBox Λ 0 T X.1) x ∧
    jarStopped δ T X (readBox Λ' 0 T X.1) x = jarStopped δ T X (readBox Λ 0 T X.1) x := by
  have h' := (readBox_spec hX Λ' 0 T _).mpr rfl
  have h := (readBox_spec hX Λ 0 T _).mpr rfl
  have he := h.unique (chronology_filter h' hs)
  have hw := (jarWalk_changed h' hX δ x).symm.trans
    ((jarWalk_filter (fun z => decide (z.1 ∈ Λ)) h'.distinct (keepMask x, 1) (fun _ _ => rfl)
      fun K i _ hi => decide_eq_true (hp K i hi)).trans
      ((congrArg (fun l => jarWalk δ T X x l (keepMask x, 1)) he.symm).trans
        (jarWalk_changed h hX δ x)))
  obtain ⟨h₁, h₂⟩ := Prod.mk.inj hw
  exact ⟨h₁, by simp only [jarStopped, h₂]⟩

theorem jarBoxRemoval.{v} : JarBoxRemoval.{v} := by
  intro Ω _ P _ N hN
  filter_upwards [(jarSearches.2 Ω P N hN).2, (depth_and_good hN).2] with ω hs hn T
  let R := extent (seek .input (candidates (N ω)) outputs inputs 0 T 0)
  let m : ℕ := 4 * R + 4
  have near (b : Marks) (K : Bits) (z : Slot) (hz : jarSlot T (N ω, b) K z = true) :
      z.1 ∈ Finset.Icc (-(m : ℤ)) m := by
    let X : JarHistory := (N ω, b)
    let t := stamp (candidates (N ω)) T z
    let g := b (slotAt (candidates (N ω)) z.1 t)
    let Y := jarMasked X K true
    let y := jarInput Y t z.1 g
    have ht : t ≤ T := arrival_horizon _ _ _ _
    have h0 : jarAncestor Y.1 Y.2 false t y = 0 := of_decide_eq_true hz
    have hr := (selected_spec (jarMasked_good (X := X) hn K true) Y.2 false t y).2.1
    have hb := (hs .input 0 T bot_le 0 K true Y.2 0 T le_rfl le_rfl (jarWindow false t)
      (fun _ hv => ⟨hv.1, hv.2.le.trans ht⟩) _ y _ _ h0 hr).2.1
    change |jarAncestor Y.1 Y.2 false t y - y| ≤ 4 * (R : ℤ) at hb
    rw [h0, zero_sub, abs_neg, abs_le] at hb
    have hi := Finset.mem_Icc.mp (jarInput_near Y t z.1 g)
    change -1 ≤ y - z.1 ∧ y - z.1 ≤ 4 at hi
    rw [Finset.mem_Icc]
    simp only [m]
    push_cast
    omega
  refine ⟨m, fun Λ hΛ b δ x => ?_⟩
  intro X J
  have hl := changed_larger (X := X) hn hΛ (near b) δ x
  have hc : ∀ᶠ k : ℕ in atTop,
      jarChanged δ T X (jarBox T X k) x = jarChanged δ T X (jarBox T X m) x ∧
      jarStopped δ T X (jarBox T X k) x = jarStopped δ T X (jarBox T X m) x := by
    filter_upwards [eventually_ge_atTop m] with k hk
    have hk' : (m : ℤ) ≤ k := by exact_mod_cast hk
    exact changed_larger (X := X) hn (Finset.Icc_subset_Icc (neg_le_neg hk') hk') (near b) δ x
  refine ⟨hl.1.trans (funext fun z => ?_), hl.2.trans ?_⟩
  · exact (stable_eq _ (hc.mono fun k h => congrFun h.1 z)).symm
  · exact (stable_eq _ (hc.mono fun k h => h.2)).symm

end TetrominoDeposition.EveryJar
