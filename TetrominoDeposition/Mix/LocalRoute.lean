/-
Le Chen. The redraw test reads only the near sites (`RedrawLocal`). A
path of at most J steps is a path of the other input. A path of more than J steps is cut after
J+1 of them and continued by stays.
-/
module

public import TetrominoDeposition.Mix.LocalTarget
public import TetrominoDeposition.Mix.RedrawRoute
public import TetrominoDeposition.Mix.NoiseValue

@[expose] public section
noncomputable section

open Function Filter Set
open scoped NNReal Topology

namespace TetrominoDeposition.Mix

open Graphical (Counts Time ring regular good)

variable {n m : Counts} {w u : Noise} {A B a t v : Time} {Z : Set ℤ} {z x y : ℤ} {q : ℝ}
  {e : Bool} {c : List ℤ}

lemma SameInBox.symm (h : SameInBox Z A B n m w u) : SameInBox Z A B m n u w := fun z hz =>
  ⟨fun t ht => ⟨((h z hz).1 t ht).1.symm,((h z hz).1 t ht).2.symm⟩,(h z hz).2.symm⟩

/-- Rings after the age A are common. -/
lemma SameInBox.ring_iff (h : SameInBox Z A B n m w u) (hn : regular n) (hm : regular m)
    (hz : z ∈ Z) (hv : v ∈ Ioc A B) : ring n z v ↔ ring m z v := by
  have ne : (𝓝[<] v).NeBot := nhdsLT_neBot_of_exists_lt ⟨A,hv.1⟩
  have h1 := (hn z).2.1.tendsto_leftLim v
  have h2 := (hm z).2.1.tendsto_leftLim v
  rw [nhds_discrete,tendsto_pure] at h1 h2
  obtain ⟨s,⟨hs1,hs2⟩,hs⟩ := ((h1.and h2).and (Ioo_mem_nhdsLT hv.1)).exists
  have e1 := ((h z hz).1 s ⟨hs.1.le,hs.2.le.trans hv.2⟩).1
  have e2 := ((h z hz).1 v ⟨hv.1.le,hv.2⟩).1
  unfold ring
  rw [← hs1,← hs2]
  exact and_congr_right fun _ => by omega

/-- The noise collected at the top of a window is common. -/
lemma SameInBox.top (h : SameInBox Z A B n m w u) (hw : ∀ i, IsCadlag (w i))
    (hu : ∀ i, IsCadlag (u i)) (hz : z ∈ Z) (ht : t ∈ Icc A B) (e : Bool) :
    topValue e (w z) t - w z A = topValue e (u z) t - u z A := by
  cases e with
  | true => exact ((h z hz).1 t ht).2
  | false =>
    rcases ht.1.eq_or_lt with rfl | hA
    · exact (h z hz).2
    have ne : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨A,hA⟩
    refine tendsto_nhds_unique ((left_tendsto (hw z) t).sub_const (w z A))
      (((left_tendsto (hu z) t).sub_const (u z A)).congr' ?_)
    filter_upwards [Ioo_mem_nhdsLT hA] with s hs
    exact ((h z hz).1 s ⟨hs.1.le,hs.2.le.trans ht.2⟩).2.symm

lemma window_mem (hv : v ∈ window e a t) : a < v ∧ v ≤ t := by
  cases e
  · exact ⟨hv.1,hv.2.le⟩
  · exact hv

/-- A path of the first input gives one of the second: the same if it has at most J steps,
and one with more than J steps otherwise. -/
lemma NoiseRoute.transfer (h : SameInBox Z A B n m w u) (hn : regular n) (hm : regular m)
    (hw : ∀ i, IsCadlag (w i)) (hu : ∀ i, IsCadlag (u i)) (ha : A ≤ a)
    (p : NoiseRoute 0 n w a e t x c y q) (hat : a ≤ t) (ht : t ≤ B) :
    ∀ J : ℕ, (∀ z : ℤ, |z - x| ≤ J → z ∈ Z) →
      (c.length ≤ J → NoiseRoute 0 m u a e t x c y q) ∧
      (J < c.length → ∃ c' y' q', J < c'.length ∧ NoiseRoute 0 m u a e t x c' y' q') := by
  induction p with
  | @stop e t x no =>
    intro J hJ
    have hx : x ∈ Z := hJ x (by simp)
    refine ⟨fun _ => (NoiseRoute.stop fun v hv hr => no v hv ?_).cast ?_,fun hc => ?_⟩
    · have := window_mem hv
      exact (h.ring_iff hn hm hx ⟨ha.trans_lt this.1,this.2.trans ht⟩).mpr hr
    · have h1 := h.top hw hu hx ⟨ha.trans hat,ht⟩ e
      have h2 := ((h x hx).1 a ⟨ha,hat.trans ht⟩).2
      linarith
    · simp at hc
  | @step e t x s i rest y q hs hit last hi tail ih =>
    intro J hJ
    have hx : x ∈ Z := hJ x (by simp)
    have hm1 := window_mem hs
    have hsB : s ≤ B := hm1.2.trans ht
    have hit' : ring m x s := (h.ring_iff hn hm hx ⟨ha.trans_lt hm1.1,hsB⟩).mp hit
    have last' : ∀ v ∈ window e a t, ring m x v → v ≤ s := fun v hv hr => by
      have := window_mem hv
      exact last v hv ((h.ring_iff hn hm hx ⟨ha.trans_lt this.1,this.2.trans ht⟩).mpr hr)
    cases J with
    | zero =>
      refine ⟨fun hc => by simp at hc,fun _ => ?_⟩
      obtain ⟨k,q',hk⟩ := stay_path hm u a x false s
      exact ⟨_,_,_,by simp,NoiseRoute.step (c := 0) hs hit' last' (Or.inr (Or.inl rfl))
        (by simpa using hk)⟩
    | succ J =>
      have near : ∀ z : ℤ, |z - (x + i)| ≤ J → z ∈ Z := fun z hz => hJ z (by
        have h1 : |i| ≤ 1 := by rcases hi with rfl | rfl | rfl <;> simp
        have h2 := abs_add_le (z - (x + i)) i
        rw [show z - (x + i) + i = z - x by ring] at h2
        push_cast
        linarith)
      obtain ⟨h1,h2⟩ := ih hm1.1.le hsB J near
      refine ⟨fun hc => ?_,fun hc => ?_⟩
      · refine (NoiseRoute.step hs hit' last' hi (h1 (by simpa using hc))).cast ?_
        have h3 := h.top hw hu hx ⟨ha.trans hat,ht⟩ e
        have h4 := ((h x hx).1 s ⟨ha.trans hm1.1.le,hsB⟩).2
        linarith
      · obtain ⟨c',y',q',hc',p'⟩ := h2 (by simpa using hc)
        exact ⟨_,_,_,by simpa using hc',NoiseRoute.step hs hit' last' hi p'⟩

lemma test_transfer {R : ℝ} {Y : Finset ℤ} (hR : 1 ≤ R)
    (h : SameInBox (nearSites R Y) A B n m w u) (hn : regular n) (hm : regular m)
    (hw : ∀ i, IsCadlag (w i)) (hu : ∀ i, IsCadlag (u i)) (ok : RedrawTest R A B Y m u) :
    RedrawTest R A B Y n w := by
  intro x hx t ht a ha e c y q p
  have h0 : 0 ≤ 30 * R := by linarith
  obtain ⟨h1,h2⟩ := p.transfer h hn hm hw hu ha.1 ha.2 ht.2 ⌊30*R⌋₊ fun z hz => ⟨x,hx,by
    have h3 := Nat.floor_le h0
    have h4 : |(z:ℝ) - x| ≤ (⌊30*R⌋₊ : ℝ) := by exact_mod_cast hz
    linarith⟩
  rcases le_or_gt c.length ⌊30*R⌋₊ with hc | hc
  · exact ok x hx t ht a ha e c y q (h1 hc)
  · obtain ⟨c',y',q',hc',p'⟩ := h2 hc
    exact absurd ((Nat.le_floor_iff h0).mpr (ok x hx t ht a ha e c' y' q' p').1) (not_le.mpr hc')

/-- **Unit F0a, first statement.** -/
theorem redrawLocal : RedrawLocal := by
  intro R A B Y hR _ n m w u hn hm hw hu h
  exact ⟨test_transfer hR h.symm hm.1 hn.1 hu hw,test_transfer hR h hn.1 hm.1 hw hu⟩

end TetrominoDeposition.Mix
