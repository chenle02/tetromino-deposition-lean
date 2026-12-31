/-
Le Chen. The wait count, part 3: deleting one launch from the field of the two colours. Every
other launch keeps its site, mark and time. Book, Chapter 15.
-/
module

public import TetrominoDeposition.Cell.IncrementPricesDrop
public import TetrominoDeposition.Cell.InsertClosure
public import TetrominoDeposition.Cell.RealPoint

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set

namespace TetrominoDeposition.Cell

open Graphical

namespace Competition

open scoped Classical

/-- A launch as its stream and its index in that stream. -/
abbrev SKey := Tag × ℕ

variable {n : Counts} {B : Bits} {x : ClockField} {s t u : Time} {Λ : Finset ℤ}
  {J K U V : List SKey} {w w₀ : SKey} {p : Tag}

def tstamp (x : ClockField) (t : Time) (w : SKey) : Time := point x w.1 t w.2

/-- The launches of a field at the sites Λ in (0,t], latest first. -/
def listed (x : ClockField) (Λ : Finset ℤ) (t : Time) (J : List SKey) : Prop :=
  (∀ w, w ∈ J ↔ w.1.1 ∈ Λ ∧ w.2 < x w.1 t) ∧
    J.Pairwise fun z w => tstamp x t w < tstamp x t z

/-- Sites and marks. -/
def sletters (J : List SKey) : List Letter := J.map Prod.fst

lemma listed.unique (h : listed x Λ t J) (h' : listed x Λ t K) : J = K := by
  let R : SKey → SKey → Prop := fun z w => tstamp x t w < tstamp x t z
  have : Std.Irrefl R := ⟨fun z => lt_irrefl (tstamp x t z)⟩
  have : IsTrans SKey R := ⟨fun _ _ _ a b => b.trans a⟩
  have : Std.Antisymm R := ⟨fun _ _ a b => absurd (a.trans b) (lt_irrefl _)⟩
  exact h.2.eq_of_mem_iff h'.2 fun w => by rw [h.1, h'.1]

/-! ### From site schedules to streams -/

/-- The stream index of a launch given by site and arrival number. -/
def streamKey (n : Counts) (B : Bits) (t : Time) (z : Key) : SKey :=
  ((z.1,B z),leftLim (stream (B z) n B z.1) (stamp n t z))

lemma streamKey_spec (hn : regular n) (B : Bits) {z : Key} (hz : z.2 < n z.1 t) :
    (streamKey n B t z).2 < fieldOf n B (z.1,B z) t ∧
      tstamp (fieldOf n B) t (streamKey n B t z) = stamp n t z := by
  obtain ⟨hr,he⟩ := arrival_spec hn hz
  have hs : ring (stream (B z) n B) z.1 (stamp n t z) :=
    (stream_ring hn B _).2 ⟨hr,by rw [show leftLim (n z.1) (stamp n t z) = z.2 from he]⟩
  exact arrival_of_ring ((decomposition n hn B).2 (B z)).1 hs (arrival_horizon _ _ _ _)

lemma listed_of_schedule (hn : regular n) (B : Bits) {L : List Key} (hL : schedule n Λ 0 t L) :
    listed (fieldOf n B) Λ t (L.map (streamKey n B t)) := by
  have ok : ∀ z ∈ L, z.2 < n z.1 t := fun z hz => ((hL.1 z).1 hz).2.2
  refine ⟨fun w => ⟨fun hw => ?_,fun hw => ?_⟩,?_⟩
  · obtain ⟨z,hz,rfl⟩ := List.mem_map.1 hw
    exact ⟨((hL.1 z).1 hz).1,(streamKey_spec hn B (ok z hz)).1⟩
  · obtain ⟨⟨i,e⟩,k⟩ := w
    have hreg := ((decomposition n hn B).2 e).1
    have hk : k < stream e n B i t := hw.2
    obtain ⟨hr,he⟩ := arrival_spec hreg hk
    set v := arrival (stream e n B) i t k
    obtain ⟨hr',hb⟩ := (stream_ring hn B e).1 hr
    obtain ⟨h₁,h₂⟩ := arrival_of_ring hn hr' (arrival_horizon _ _ _ _ : v ≤ t)
    refine List.mem_map.2 ⟨(i,leftLim (n i) v),(hL.1 _).2 ⟨hw.1,?_,h₁⟩,?_⟩
    · change n i 0 ≤ _; rw [(hn i).1]; exact Nat.zero_le _
    · have hs : stamp n t (i,leftLim (n i) v) = v := h₂
      simp only [streamKey, hs, hb, he]
  · rw [List.pairwise_map]
    refine hL.2.imp_of_mem fun hz hw h => ?_
    rwa [(streamKey_spec hn B (ok _ hz)).2, (streamKey_spec hn B (ok _ hw)).2]

lemma sletters_key (n : Counts) (B : Bits) (t : Time) (L : List Key) :
    sletters (L.map (streamKey n B t)) = letters B L := by
  simp only [sletters, letters, List.map_map]; rfl

/-! ### Deletion -/

/-- Take one launch at time u out of the stream p. -/
def removeAt (p : Tag) (u : Time) (x : ClockField) : ClockField :=
  fun q v => if p = q ∧ u ≤ v then x q v - 1 else x q v

lemma remove_insert (p : Tag) (u : Time) (x : ClockField) :
    removeAt p u (insertAt p u x) = x := by
  funext q v
  by_cases h : p = q ∧ u ≤ v
  · simp only [removeAt, insertAt, h, and_self, ite_true, Nat.add_sub_cancel]
  · simp only [removeAt, insertAt, h, ite_false, Nat.add_zero]

/-- The new index of a surviving launch. -/
def shiftKey (w₀ w : SKey) : SKey := if w.1 = w₀.1 ∧ w₀.2 < w.2 then (w.1,w.2-1) else w

lemma shiftKey_tag (w₀ w : SKey) : (shiftKey w₀ w).1 = w.1 := by
  unfold shiftKey; split_ifs <;> rfl

/-- Surviving launches keep their times. The hypothesis says that w₀ is the
launch of its stream at time u. -/
lemma tstamp_remove (h₀ : ∀ v, u ≤ v ↔ w₀.2 < x w₀.1 v) (hne : w ≠ w₀) :
    tstamp (removeAt w₀.1 u x) t (shiftKey w₀ w) = tstamp x t w := by
  obtain ⟨p,k₀⟩ := w₀
  obtain ⟨q,k⟩ := w
  have key : ∀ j j' : ℕ, (∀ v, j < removeAt p u x q v ↔ j' < x q v) →
      point (removeAt p u x) q t j = point x q t j' := by
    intro j j' h
    unfold point arrival
    refine iInf_congr fun m => ?_
    exact if_congr (h _) rfl rfl
  by_cases hq : q = p
  · subst hq
    have hk : k ≠ k₀ := fun e => hne (by rw [e])
    by_cases hlt : k₀ < k
    · have e : shiftKey (q,k₀) (q,k) = (q,k-1) := by simp [shiftKey, hlt]
      rw [e]
      refine key (k-1) k fun v => ?_
      have := h₀ v
      simp only [removeAt, true_and]
      split_ifs with hv
      · omega
      · have : ¬ k₀ < x q v := fun h => hv (this.2 h)
        omega
    · have e : shiftKey (q,k₀) (q,k) = (q,k) := by simp [shiftKey, hlt]
      rw [e]
      refine key k k fun v => ?_
      have := h₀ v
      simp only [removeAt, true_and]
      split_ifs with hv
      · have : k₀ < x q v := this.1 hv
        omega
      · rfl
  · have e : shiftKey (p,k₀) (q,k) = (q,k) := by simp [shiftKey, hq]
    rw [e]
    refine key k k fun v => ?_
    have : ¬ (p = q ∧ u ≤ v) := fun h => hq h.1.symm
    simp only [removeAt, this, ite_false]

lemma listed_remove (h₀ : ∀ v, u ≤ v ↔ w₀.2 < x w₀.1 v) (h : listed x Λ t (U ++ w₀::V)) :
    listed (removeAt w₀.1 u x) Λ t (U.map (shiftKey w₀) ++ V.map (shiftKey w₀)) := by
  have hp := List.pairwise_append.1 h.2
  have hV := List.pairwise_cons.1 hp.2.1
  have ne : ∀ w ∈ U ++ V, w ≠ w₀ := by
    rintro w hw rfl
    rcases List.mem_append.1 hw with g|g
    · exact lt_irrefl _ (hp.2.2 _ g _ List.mem_cons_self)
    · exact lt_irrefl _ (hV.1 _ g)
  have mem : ∀ w, w ∈ U ++ V ↔ (w.1.1 ∈ Λ ∧ w.2 < x w.1 t) ∧ w ≠ w₀ := by
    intro w
    rw [← h.1]
    constructor
    · intro hw
      refine ⟨?_,ne w hw⟩
      rcases List.mem_append.1 hw with g|g
      · exact List.mem_append_left _ g
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ g)
    · rintro ⟨hw,hn⟩
      rcases List.mem_append.1 hw with g|g
      · exact List.mem_append_left _ g
      · exact List.mem_append_right _ ((List.mem_cons.1 g).resolve_left hn)
  have hk₀ : w₀.2 < x w₀.1 t := ((h.1 w₀).1 (List.mem_append_right _ List.mem_cons_self)).2
  have hut : u ≤ t := (h₀ t).2 hk₀
  rw [← List.map_append]
  refine ⟨fun w' => ?_,?_⟩
  · rw [List.mem_map]
    constructor
    · rintro ⟨w,hw,rfl⟩
      obtain ⟨⟨g₁,g₂⟩,g₃⟩ := (mem w).1 hw
      rw [shiftKey_tag]
      refine ⟨g₁,?_⟩
      by_cases hq : w₀.1 = w.1
      · have hk : w.2 ≠ w₀.2 := fun e => g₃ (Prod.ext hq.symm e)
        simp only [removeAt, hq, hut, and_self, ite_true]
        rw [hq] at hk₀
        unfold shiftKey
        split_ifs with g
        · change w.2 - 1 < _; omega
        · have : ¬ w₀.2 < w.2 := fun e => g ⟨hq.symm,e⟩
          omega
      · have : shiftKey w₀ w = w := ite_eq_right fun g => hq g.1.symm
        rw [this]
        simpa only [removeAt, hq, false_and, ite_false] using g₂
    · rintro ⟨g₁,g₂⟩
      by_cases hq : w₀.1 = w'.1
      · simp only [removeAt, hq, hut, and_self, ite_true] at g₂
        by_cases hlt : w'.2 < w₀.2
        · refine ⟨w',(mem _).2 ⟨⟨g₁,by omega⟩,fun e => by rw [e] at hlt; omega⟩,?_⟩
          exact ite_eq_right fun g => by omega
        · refine ⟨(w'.1,w'.2+1),(mem _).2 ⟨⟨g₁,by change w'.2+1 < x w'.1 t; omega⟩,fun e => ?_⟩,?_⟩
          · have := congrArg Prod.snd e; change w'.2+1 = w₀.2 at this; omega
          · have : w'.1 = w₀.1 ∧ w₀.2 < w'.2+1 := ⟨hq.symm,by omega⟩
            simp only [shiftKey, this, and_self, ite_true, Nat.add_sub_cancel]
            exact Prod.ext hq rfl
      · simp only [removeAt, hq, false_and, ite_false] at g₂
        exact ⟨w',(mem _).2 ⟨⟨g₁,g₂⟩,fun e => hq (by rw [e])⟩,ite_eq_right fun g => hq g.1.symm⟩
  · rw [List.pairwise_map]
    have hUV : (U ++ V).Pairwise fun z w => tstamp x t w < tstamp x t z :=
      List.pairwise_append.2 ⟨hp.1,hV.2,fun a ha b hb => hp.2.2 a ha b (List.mem_cons_of_mem _ hb)⟩
    refine hUV.imp_of_mem fun ha hb g => ?_
    rwa [tstamp_remove h₀ (ne _ ha), tstamp_remove h₀ (ne _ hb)]

lemma sletters_shift (w₀ : SKey) (J : List SKey) : sletters (J.map (shiftKey w₀)) = sletters J := by
  simp only [sletters, List.map_map]
  exact List.map_congr_left fun w _ => shiftKey_tag w₀ w

/-! ### Joint measurability -/

lemma tstamp_meas (t : Time) (w : SKey) : Measurable fun x : ClockField => tstamp x t w :=
  point_meas w.1 t w.2

lemma tstamp_lt_set (t : Time) (w z : SKey) :
    MeasurableSet {x : ClockField | tstamp x t w < tstamp x t z} :=
  measurableSet_lt (tstamp_meas t w) (tstamp_meas t z)

lemma listed_set (Λ : Finset ℤ) (t : Time) (J : List SKey) :
    MeasurableSet {x : ClockField | listed x Λ t J} := by
  have order : ∀ J : List SKey, MeasurableSet
      {x : ClockField | J.Pairwise fun z w => tstamp x t w < tstamp x t z} := by
    intro J
    induction J with
    | nil =>
      have e : {x : ClockField | ([] : List SKey).Pairwise fun z w =>
          tstamp x t w < tstamp x t z} = univ := eq_univ_of_forall fun _ => List.Pairwise.nil
      rw [e]; exact MeasurableSet.univ
    | cons z J ih =>
      have e : {x : ClockField | (z::J).Pairwise fun z w => tstamp x t w < tstamp x t z} =
          (⋂ w : {w : SKey // w ∈ J}, {x : ClockField | tstamp x t w.1 < tstamp x t z}) ∩
            {x : ClockField | J.Pairwise fun z w => tstamp x t w < tstamp x t z} := by
        ext x
        rw [mem_ofPred_eq, List.pairwise_cons, mem_inter_iff, mem_iInter]
        exact and_congr_left fun _ => ⟨fun h w => h w.1 w.2,fun h w hw => h ⟨w,hw⟩⟩
      rw [e]
      exact MeasurableSet.inter (MeasurableSet.iInter fun w => tstamp_lt_set t w.1 z) ih
  have e : {x : ClockField | listed x Λ t J} =
      (⋂ w : SKey, {x : ClockField | w ∈ J ↔ w.1.1 ∈ Λ ∧ w.2 < x w.1 t}) ∩
        {x : ClockField | J.Pairwise fun z w => tstamp x t w < tstamp x t z} := by
    ext x; rw [mem_inter_iff, mem_iInter]; rfl
  rw [e]
  refine MeasurableSet.inter (MeasurableSet.iInter fun w => ?_) (order J)
  have hx : Measurable fun x : ClockField => x w.1 t :=
    (measurable_pi_apply t).comp (measurable_pi_apply w.1)
  have h : MeasurableSet {x : ClockField | w.1.1 ∈ Λ ∧ w.2 < x w.1 t} :=
    MeasurableSet.inter (MeasurableSet.const (w.1.1 ∈ Λ)) (measurableSet_lt measurable_const hx)
  by_cases hw : w ∈ J
  · simp only [hw, true_iff]; exact h
  · simp only [hw, false_iff]; exact h.compl

lemma remove_meas (p : Tag) : Measurable fun z : ClockField × Time => removeAt p z.2 z.1 := by
  refine Measurable.of_eval fun q => Measurable.of_eval fun v => ?_
  have hx : Measurable fun z : ClockField × Time => z.1 q v :=
    (measurable_pi_apply v).comp ((measurable_pi_apply q).comp measurable_fst)
  refine Measurable.ite ?_ (hx.sub_const 1) hx
  exact (MeasurableSet.const _).inter (measurableSet_le measurable_snd measurable_const)

end Competition

end TetrominoDeposition.Cell
