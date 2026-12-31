/-
Le Chen. I10i, P:sh-bar-count V.4. Rightmost winners for bar payments. Book, Chapters 16
and 20.
-/
module

public import TetrominoDeposition.Sh.UprightMeet.RallyScore

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Set

namespace TetrominoDeposition.Sh.Upright.Trace.Meet

open Cell (AxisZ)
open Shells
open Shells.Diameter (slab)

open CuttingPlanarity (cutting exists_preferred first_reversal prefer_start prefer_switch
  meet_symm meet_join)
open Selected.Rally (whole)

variable {X : AxisZ} {T W : ℝ} {m n : ℕ} {site : Fin m → ℤ} {r : Fin m → ℝ}
  {p q : History} {c d : Layer} {G : ℤ → ℝ}

/-- The list maximizes over entries. Two different prices at one site
are two candidates in this finite maximum. -/
private lemma has_winner (hg : ∀ x ∈ siteWindow 0 W, BestFrom (slab 0 T X) x (G x))
    (hm : 0 < m) (hs : ∀ k, site k ∈ siteWindow 0 W) (r : Fin m → ℝ) :
    ∃ p, Near X 0 T (Free site r) 0 p := by
  obtain ⟨i,_,hmax⟩ := Set.exists_max_image (univ : Set (Fin m))
    (fun k => r k + G (site k)) Set.finite_univ ⟨⟨0,hm⟩,mem_univ _⟩
  obtain ⟨p,hp,hi,hv⟩ := (hg _ (hs i)).1
  have hs' : scored (Free site r) p (r i + G (site i)) :=
    price_iff.mpr ⟨i,hi.symm,by rw [hv]⟩
  refine ⟨p,hp,_,r i + G (site i),hs',⟨⟨p,hp,hs'⟩,?_⟩,(sub_self _).le⟩
  rintro s ⟨q,hq,hq'⟩
  obtain ⟨k,hk,rfl⟩ := price_iff.mp hq'
  have hu : pay q ≤ G (site k) := (hg _ (hs k)).2 ⟨q,hq,hk.symm,rfl⟩
  exact (add_le_add (le_refl (r k)) hu).trans (hmax k (mem_univ k))

/-- A strict improvement on any face yields a first strict improvement.
The order is the ordinary H01b order, but the winners use bar payments. -/
lemma chosen_exists (hx : RegularAxis X) (hf : FiniteSearch X)
    (hg : ∀ x ∈ siteWindow 0 W, BestFrom (slab 0 T X) x (G x))
    (hm : 0 < m) (hs : ∀ k, site k ∈ siteWindow 0 W) (r : Fin m → ℝ) :
    ∃ p, Chosen T site r true X p := by
  have hfin : {p | Near X 0 T (Free site r) 0 p}.Finite := by
    refine (Set.finite_iUnion fun i : Fin m => hf none (before 0) (after T) (site i)).subset ?_
    intro p hp
    change Near X 0 T (Free site r) 0 p at hp
    obtain ⟨i,hi⟩ := near_start hp
    exact mem_iUnion.mpr ⟨i,whole.mp hp.1,hi.symm⟩
  obtain ⟨p,hp,hmax⟩ := exists_preferred true (before 0) (after T) hfin (has_winner hg hm hs r)
  change Near X 0 T (Free site r) 0 p at hp
  refine ⟨p,hp,?_⟩
  intro q hq c hc
  change q.site c ≤ p.site c
  have h₁ := whole.mp hp.1
  have h₂ := whole.mp hq.1
  apply le_of_not_gt
  intro hlt
  by_cases hh : p.start < q.start
  · exact hmax q hq (prefer_start (right := true) h₁ h₂ hh)
  obtain ⟨t,ht,hl,hb,hm',lt⟩ := first_reversal hx h₂ h₁ (le_of_not_gt hh)
    (h₁.2.1.symm.trans_le hc.2.1) hlt
  exact hmax _ (swap_winner hp hq (meet_symm hm'))
    (prefer_switch (right := true) h₁ h₂ ht hl hb (meet_symm hm') lt)

/-- After a meeting each rightmost path dominates the other's suffix,
even if the two winning lists and their offers differ. -/
private lemma tail_le {other : Fin n → ℤ} {u : Fin n → ℝ}
    (hp : Chosen T site r true X p) (hq : Chosen T other u true X q)
    (hm : p.MeetsAt q none c) (hd : IsLayer none d) (hw : d ∈ Icc c (after T)) :
    q.site d ≤ p.site d := by
  have h₁ := whole.mp hp.1.1
  have h₂ := whole.mp hq.1.1
  have ho : p.On none d := ⟨hd,hm.1.2.1.trans hw.1,hw.2.trans_eq h₁.2.2.symm⟩
  have hv := hp.2 _ (swap_winner hp.1 hq.1 hm) d ho
  rw [(meet_join (cutting _) h₁ h₂ hm).2.2.2.2 d hw] at hv
  exact hv

lemma tail_eq {other : Fin n → ℤ} {u : Fin n → ℝ}
    (hp : Chosen T site r true X p) (hq : Chosen T other u true X q)
    (hm : p.MeetsAt q none c) (hd : IsLayer none d) (hw : d ∈ Icc c (after T)) :
    p.site d = q.site d :=
  le_antisymm (tail_le hq hp (meet_symm hm) hd hw) (tail_le hp hq hm hd hw)

end TetrominoDeposition.Sh.Upright.Trace.Meet
