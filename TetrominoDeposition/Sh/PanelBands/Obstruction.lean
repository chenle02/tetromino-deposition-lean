/-
Le Chen. Square V.3 Chapter 20. Association for the finite collection of overlapping short
panels. The complement calculation follows Shells.ForceEvent.together.
-/
module

public import TetrominoDeposition.Sh.PanelBands.Window

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
namespace TetrominoDeposition.Sh.PanelBands
open Cell (AxisZ)
open Graphical Shells
open Diameter (Region ClockLaw)
open Variables (Scales)
universe u

lemma avoid_all {ι : Type} [Fintype ι] {μ : Measure AxisZ} [IsProbabilityMeasure μ]
    (hμ : ClockLaw μ) {D : Region} (hD : D.lo < D.hi) (hf : D.sites.Finite)
    {A : ι → Set AxisZ} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ i, MeasurableSet (A i) ∧ D.Local (fun X => X ∈ A i) ∧ D.Increasing (A i) ∧
      μ.real (A i) ≤ 1-c) :
    ∃ U, MeasurableSet U ∧ (∀ i, A i ⊆ U) ∧ μ.real U ≤ 1-c^Fintype.card ι := by
  classical
  have aux (s : Finset ι) :
      ∃ U, MeasurableSet U ∧ (∀ i ∈ s, A i ⊆ U) ∧ D.Increasing U ∧
        c^s.card ≤ μ.real Uᶜ := by
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨∅,MeasurableSet.empty,by simp,?_,by simp⟩
      exact fun _ _ _ _ _ _ _ _ _ _ hx => hx
    | @insert i s hi ih =>
      obtain ⟨U,mu,hu,iu,pu⟩ := ih
      obtain ⟨mi,li,ii,pi⟩ := h i
      refine ⟨U ∪ A i,mu.union mi,?_,?_,?_⟩
      · intro j hj
        rcases Finset.mem_insert.mp hj with rfl|hj
        · exact subset_union_right
        · exact (hu j hj).trans subset_union_left
      · intro X Y hx hy t ht z hz hq hn hw
        exact hw.imp (iu X Y hx hy t ht z hz hq hn) (ii X Y hx hy t ht z hz hq hn)
      · have ha := hμ.association D hD hf (A i) U mi mu li ii iu
        have h₁ := measureReal_union_add_inter (μ := μ) (s := U) (t := A i) mi
        rw [inter_comm] at h₁
        have pc : c ≤ μ.real (A i)ᶜ := by rw [probReal_compl_eq_one_sub mi]; linarith
        rw [Finset.card_insert_of_notMem hi,pow_succ]
        refine (mul_le_mul pu pc hc measureReal_nonneg).trans ?_
        rw [probReal_compl_eq_one_sub mu,probReal_compl_eq_one_sub mi,
          probReal_compl_eq_one_sub (mu.union mi)]
        nlinarith
  obtain ⟨U,mU,hU,_,pU⟩ := aux Finset.univ
  rw [probReal_compl_eq_one_sub mU,Finset.card_univ] at pU
  exact ⟨U,mU,fun i => hU i (Finset.mem_univ _),by linarith⟩

variable {S : Scales} {v k d r t₀ : ℝ}

/-- Every site of the large band lies in a tested starting bin.
Keep a strictly positive probability for the simultaneous absence of
cheap closed crossings, using the same fraction before every space. -/
lemma obstruct {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N : Ω → Counts} (hn : Clocks P N) (htail : Tail.{u} S v k d r t₀)
    (hk : 0 < k) (hr : 0 < r) {m l : ℕ} (hm : 1 ≤ m)
    {s a L : ℝ} (hs : 0 < s) (ht : t₀ ≤ s) (ha : a+m*s ≤ 0)
    (hL : L+2 ≤ k/(2*r)*S.B s) {J : Set ℤ} (hJ : J.Finite)
    (c : Fin l → ℤ) (hc : ∀ x ∈ J, ∃ j, x ∈ siteWindow (c j) (d*S.W s)) :
    ∃ U, MeasurableSet U ∧
      (∀ X, RegularAxis X → X ∉ U → ∀ j : ℕ, j < m →
        ∀ p, ¬ BoxCrossing v (a+j*s) (a+j*s+s) L J X p) ∧
        (law P N).real U ≤ 1-(1-Real.exp (-(k/2)))^(m*l) := by
  have := (gridData hn).probability
  let D := Region.mk a (a+m*s) J
  have hm' : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  have hD : D.lo < D.hi := lt_add_of_pos_right _ (mul_pos hm' hs)
  choose A hA using fun z : Fin m × Fin l => trial_read v (a+z.1.val*s)
    (a+z.1.val*s+s) L J (siteWindow (c z.2) (d*S.W s))
  have ht' (j : Fin m) : a+j.val*s+s ≤ a+m*s := by
    have h : (j.val:ℝ)+1 ≤ m := by exact_mod_cast j.isLt
    linarith only [mul_le_mul_of_nonneg_right h hs.le]
  have hprob : 0 ≤ 1-Real.exp (-(k/2)) := sub_nonneg.mpr
    (Real.exp_le_one_iff.mpr (by linarith))
  obtain ⟨U,mU,hU,hu⟩ := avoid_all (A := A) (clockLaw hn) hD hJ hprob (by
    intro z
    have hx : a ≤ a+z.1.val*s := le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hs.le)
    refine ⟨(hA z).1,trial_local (D := D) hx (ht' z.1) Subset.rfl (hA z),
      trial_increasing (lt_add_of_pos_right _ hs) (hA z),?_⟩
    rw [sub_sub_cancel,show -(k/2) = r*(k/(2*r))-k by field_simp; ring]
    exact trial_bound hn htail ht ((ht' z.1).trans ha) hL (hA z))
  refine ⟨U,mU,?_,by simpa only [Fintype.card_prod,Fintype.card_fin] using hu⟩
  intro X hx hu' j hj p hp
  obtain ⟨i,hi⟩ := hc _ (start_mem hp.1.1 hp.2)
  exact hu' (hU (⟨j,hj⟩,i) ((hA _).2 X hx |>.mpr ⟨p,hp,hi⟩))

end TetrominoDeposition.Sh.PanelBands
