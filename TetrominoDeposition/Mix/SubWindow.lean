/-
Le Chen. The launches of one window at fewer sites: the packet and the fixed boxes have the
same quiet sites and the same ordinary letters. The words up to a time are compared by the
uniqueness of the schedule; the window is what is left after its common end is cancelled.
-/
module

public import TetrominoDeposition.Mix.GoodWindows
public import TetrominoDeposition.Cell.PhysicalSchedule
public import TetrominoDeposition.Cell.BoxSchedule
public import TetrominoDeposition.Cell.LabelSlice

@[expose] public section
noncomputable section

namespace TetrominoDeposition.Mix

open Graphical Cell Competition

variable {n : Counts} {B : Bits} {a d m : ℤ} {K L : ℕ} [NeZero K] [NeZero L] {s t : Time}

/-- The launches of the window at all sites of the box, the last one included. -/
def siteWindow (d : ℤ) (L : ℕ) [NeZero L] (n : Counts) (B : Bits) (s t : Time) : List Letter :=
  (windowWord d L n B s t).map (locateLabel d)

/-- The letters at the K sites from a on. -/
def atSites (a : ℤ) (K : ℕ) (z : Letter) : Bool := decide (a ≤ z.1 ∧ z.1 < a+K)

lemma sub_raw (hn : regular n) (h₁ : d ≤ a) (h₂ : a+K ≤ d+L) (B : Bits) (t : Time) :
    (raw d L n B t).filter (atSites a K) = raw a K n B t := by
  obtain ⟨J,hJ,e⟩ := raw_schedule hn a K B t
  obtain ⟨D,hD,e'⟩ := raw_schedule hn d L B t
  have hr : schedule n (Finset.Ico a (a+K)) 0 t
      (D.filter fun z => decide (a ≤ z.1 ∧ z.1 < a+K)) := by
    refine ⟨fun z => ?_,hD.2.filter _⟩
    simp only [List.mem_filter,hD.1,decide_eq_true_eq,Finset.mem_Ico]
    constructor
    · exact fun h => ⟨h.2,h.1.2⟩
    · exact fun h => ⟨⟨by omega,h.2⟩,h.1⟩
  rw [← e,← e',hJ.unique hr]
  unfold Competition.letters
  rw [List.filter_map]
  rfl

lemma raw_split (hn : regular n) (B : Bits) (d : ℤ) (L : ℕ) [NeZero L] (hst : s ≤ t) :
    raw d L n B t = siteWindow d L n B s t ++ raw d L n B s := by
  have h := split_segment hn B d L hst le_rfl
  have e : windowWord d L n B t t = [] := by simp [windowWord]
  simp only [e,List.nil_append,split_at_zero hn] at h
  unfold raw siteWindow
  rw [h,List.map_append]

/-- The window at fewer sites is a part of the window. -/
lemma sub_window (hn : regular n) (h₁ : d ≤ a) (h₂ : a+K ≤ d+L) (B : Bits) (hst : s ≤ t) :
    (siteWindow d L n B s t).filter (atSites a K) = siteWindow a K n B s t := by
  have h := sub_raw hn h₁ h₂ B t
  rw [raw_split hn B d L hst,raw_split hn B a K hst,List.filter_append,sub_raw hn h₁ h₂ B s] at h
  exact List.append_cancel_right h

/-- The launches of the vacancy do not matter for a quiet pair of ordinary sites. -/
lemma window_quiet (hm : m+2 < d+L) (w : List (Label L)) :
    Quiet m (w.map (decode d)) ↔
      ∀ z ∈ w.map (locateLabel d), z.2 = true → z.1 ≠ m ∧ z.1 ≠ m+1 := by
  simp only [Quiet,List.forall_mem_map]
  refine forall₂_congr fun z _ => imp_congr_right fun _ => ?_
  have hz := z.1.val_lt
  simp only [decode,locateLabel,ne_eq]
  split_ifs with h
  · simp only [Option.some.injEq]
  · simp only [not_false_eq_true,and_self,true_iff]
    omega

/-- The label in the box word of an ordinary letter. -/
def siteLabel (m : ℤ) (K : ℕ) (z : Letter) : Option (Label K) :=
  if m < z.1 ∧ z.1 ≤ m+K then some (((z.1-m-1).toNat : ZMod K),z.2) else none

omit [NeZero K] in
lemma drop_box (hm : m+K+1 < d+L) (w : List (Label L)) :
    dropVacancy K (boxPart m K (w.map (decode d))) =
      (w.map (locateLabel d)).filterMap (siteLabel m K) := by
  unfold dropVacancy boxPart
  rw [List.filterMap_filterMap,List.filterMap_map,List.filterMap_map]
  congr 1
  funext z
  have hz := z.1.val_lt
  simp only [Function.comp_apply,decode,locateLabel,siteLabel]
  by_cases h : z.1.val+1 < L
  · simp only [h,ite_true,boxCode]
    by_cases hj : m < d+z.1.val ∧ d+z.1.val ≤ m+K
    · have hv : (((d+z.1.val-m-1).toNat : ℕ) : ZMod (K+1)).val = (d+z.1.val-m-1).toNat :=
        ZMod.val_natCast_of_lt (by omega)
      have hl : (d+z.1.val-m-1).toNat < K := by omega
      simp only [hj,and_self,ite_true,Option.bind_some,hv,hl]
    · simp only [hj,ite_false,Option.bind_none]
  · have hj : ¬ (m < d+z.1.val ∧ d+z.1.val ≤ m+K) := by omega
    have hv : ((K:ℕ) : ZMod (K+1)).val = K := ZMod.val_natCast_of_lt (Nat.lt_succ_self K)
    simp only [h,ite_false,boxCode,Option.bind_some,hv,lt_irrefl,hj]

lemma label_window (w : List (Label K)) :
    (w.map (locateLabel (m+1))).filterMap (siteLabel m K) = w := by
  rw [List.filterMap_map]
  have : siteLabel m K ∘ locateLabel (m+1) = some := by
    funext z
    have hz := z.1.val_lt
    have h : m < m+1+z.1.val ∧ m+1+z.1.val ≤ m+K := by omega
    have e : (m+1+(z.1.val:ℤ)-m-1).toNat = z.1.val := by omega
    simp only [Function.comp_apply,locateLabel,siteLabel,h,and_self,ite_true,e,
      ZMod.natCast_zmod_val]
  rw [this,List.filterMap_some]

/-- The labels of the box in a larger window. -/
lemma window_labels (hn : regular n) (h₁ : d ≤ m+1) (h₂ : m+1+K ≤ d+L) (B : Bits) (hst : s ≤ t) :
    (siteWindow d L n B s t).filterMap (siteLabel m K) = windowWord (m+1) K n B s t := by
  have hsub := sub_window (a:=m+1) (K:=K) hn h₁ h₂ B hst
  refine Eq.trans ?_ (label_window (m:=m) (windowWord (m+1) K n B s t))
  change (siteWindow _ _ n B s t).filterMap _ = (siteWindow _ _ n B s t).filterMap _
  rw [← hsub,List.filterMap_filter]
  congr 1
  funext z
  by_cases h : m < z.1 ∧ z.1 ≤ m+K
  · have : atSites (m+1) K z = true := by
      simp only [atSites,decide_eq_true_eq]
      omega
    simp only [this,ite_true]
  · simp only [siteLabel,h,ite_false,ite_self]

/-- **same_window.** The packet and the fixed boxes have the same quiet sites and the same ordinary
letters. -/
theorem same_window : SameWindow := by
  intro n hn B s t hst q
  refine ⟨fun Q m hQ h₁ h₂ => ?_,fun m K _ h₁ h₂ => ?_⟩
  · have hsub := sub_window (d:=(-q:ℤ)) (L:=2*q+2) (a:=(-Q:ℤ)) (K:=2*Q+2) hn (by omega)
      (by push_cast; omega) B hst
    change Quiet m ((windowWord _ _ n B s t).map _) ↔ Quiet m ((windowWord _ _ n B s t).map _)
    rw [window_quiet (by push_cast; omega),window_quiet (by push_cast; omega)]
    change (∀ z ∈ siteWindow _ _ n B s t, _) ↔ ∀ z ∈ siteWindow _ _ n B s t, _
    rw [← hsub]
    constructor
    · exact fun h z hz => h z (List.mem_filter.1 hz).1
    · intro h z hz he
      by_contra hc
      have hz' : z.1 = m ∨ z.1 = m+1 := by tauto
      have : atSites (-Q:ℤ) (2*Q+2) z = true := by
        simp only [atSites,decide_eq_true_eq]
        push_cast
        omega
      have := h z (List.mem_filter.2 ⟨hz,this⟩) he
      tauto
  · change dropVacancy K (boxPart m K ((windowWord _ _ n B s t).map _)) = _
    rw [drop_box (by push_cast; omega)]
    exact window_labels hn h₁ (by push_cast; omega) B hst

end TetrominoDeposition.Mix
