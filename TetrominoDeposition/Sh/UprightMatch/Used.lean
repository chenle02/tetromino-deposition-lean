/-
Le Chen. T:sh-order, I14b, I14c. The bar form of Exchange/MatchUsed.
-/
module

public import TetrominoDeposition.Sh.UprightMatch.Defs
public import TetrominoDeposition.Sh.UprightMatch.Trade
public import TetrominoDeposition.Sh.UprightMatch.Marks
public import TetrominoDeposition.Shells.Interior.CylSlice
public import TetrominoDeposition.Shells.PassageAgreement.Window
public import TetrominoDeposition.Shells.Variables.Passive

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Set

namespace TetrominoDeposition.Sh.Upright.MatchPort

open Exchange Exchange.Match

open Cell (AxisZ Tag)
open Shells Shells.Variables Shells.PassageAgreement Shells.Interior

variable {X Y : AxisZ} {o : ZeroOption} {p : History} {a b : Layer} {Q : Set (ℝ × Tag)}

/-- At time t the path stands at the site of a launch of Q. -/
def Used (Q : Set (ℝ × Tag)) (p : History) (t : ℝ) : Prop :=
  ∃ e, (t,(p.site (before t),e)) ∈ Q

/-- A path that uses no added launch between two layers sees the same launches there. -/
lemma sees_unused (h : ∀ t z, Launch Y t z ↔ Launch X t z ∨ (t,z) ∈ Q)
    (hn : ∀ t, a ≤ before t → after t ≤ b → ¬ Used Q p t) : SeesSame Y X p a b :=
  fun t h1 h2 e => (h t _).trans (or_iff_left fun hq => hn t h1 h2 ⟨e,hq⟩)

/-- The two layers of a time between two layers of the path are layers of the path. -/
lemma used_on (ha : p.On o a) (hb : p.On o b) {t : ℝ} (h1 : a ≤ before t) (h2 : after t ≤ b) :
    p.On o (before t) ∧ p.On o (after t) :=
  ⟨⟨before_layer o t,ha.2.1.trans h1,(before_after t).le.trans (h2.trans hb.2.2)⟩,
    ⟨after_layer o t,ha.2.1.trans (h1.trans (before_after t).le),h2.trans hb.2.2⟩⟩

/-- The portions of a path in the strips I, taken in their order. In each strip with a used
launch the portion runs from just before the first to just after the last one. The gaps
see the same launches in both fields, and so does the part after the last portion. Mark
holds the layers at which a gap may start. -/
theorem split_strips (hQ : Q.Finite) (h : ∀ t z, Launch Y t z ↔ Launch X t z ∨ (t,z) ∈ Q)
    {I : Fin 4 → Set ℝ} (hI : ∀ i j, i < j → ∀ t ∈ I i, ∀ u ∈ I j, t < u) {v C : ℝ}
    {Mark : Layer → Prop} (hb : p.On o b)
    (hM : ∀ t, Used Q p t → after t ≤ b → Mark (after t))
    (hg : ∀ c t, p.On o c → Mark c → Used Q p t → c ≤ before t → after t ≤ b →
      SeesSame Y X p c (before t) → -C ≤ (cost v (p.restrict c (before t)))) :
    ∀ (ls : List (Fin 4)) (a : Layer), ls.Pairwise (· < ·) → p.On o a → Mark a →
      (∀ t, a ≤ before t → after t ≤ b → Used Q p t → ∃ i ∈ ls, t ∈ I i) →
      ∃ (l : List (Fin 4)) (z : Fin 4 → Layer × Layer), l.Sublist ls ∧
        Portions o p v C a (l.map z) ∧ SeesSame Y X p (lastEnd a (l.map z)) b ∧
        ∀ i ∈ l, ∃ t₀ ∈ I i, ∃ t₁ ∈ I i, t₀ ≤ t₁ ∧ z i = (before t₀,after t₁) ∧
          a ≤ before t₀ ∧ after t₁ ≤ b ∧ Used Q p t₀ ∧ Used Q p t₁ ∧
          ∀ t ∈ I i, a ≤ before t → after t ≤ b → Used Q p t → t ∈ Icc t₀ t₁
  | [], a, _, _, _, hc => ⟨[],fun _ => (a,a),.slnil,trivial,
      sees_unused h fun t h1 h2 hu => by simpa using hc t h1 h2 hu,by simp⟩
  | i :: ls, a, hs, ha, ma, hc => by
      obtain ⟨hi,hs⟩ := List.pairwise_cons.mp hs
      let M : Set ℝ := {t | t ∈ I i ∧ a ≤ before t ∧ after t ≤ b ∧ Used Q p t}
      have hF : M.Finite := (hQ.image Prod.fst).subset fun t ⟨_,_,_,e,he⟩ => ⟨_,he,rfl⟩
      rcases M.eq_empty_or_nonempty with h0 | h0
      · obtain ⟨l,z,h1,h2⟩ := split_strips hQ h hI hb hM hg ls a hs ha ma fun t h1 h2 hu => by
          obtain ⟨j,hj,ht⟩ := hc t h1 h2 hu
          rcases List.mem_cons.mp hj with rfl | hj
          · exact absurd (show t ∈ M from ⟨ht,h1,h2,hu⟩) (h0 ▸ notMem_empty t)
          · exact ⟨j,hj,ht⟩
        exact ⟨l,z,h1.cons i,h2⟩
      obtain ⟨t₀,m₀,l₀⟩ := hF.exists_minimalFor id M h0
      obtain ⟨t₁,m₁,l₁⟩ := hF.exists_maximalFor id M h0
      have lo (t) (ht : t ∈ M) : t₀ ≤ t := (le_total t₀ t).elim id fun h => l₀ ht h
      have up (t) (ht : t ∈ M) : t ≤ t₁ := (le_total t t₁).elim id fun h => l₁ ht h
      have h01 := lo _ m₁
      have o₀ := (used_on ha hb m₀.2.1 m₀.2.2.1).1
      have o₁ := (used_on ha hb m₁.2.1 m₁.2.2.1).2
      have h1a : a ≤ after t₁ := m₁.2.1.trans (before_after t₁).le
      have hsame : SeesSame Y X p a (before t₀) := sees_unused h fun t h1 h2 hu => by
        have hlt := after_le_before.mp h2
        have h3 := h2.trans ((before_after t₀).le.trans m₀.2.2.1)
        obtain ⟨j,hj,ht⟩ := hc t h1 h3 hu
        rcases List.mem_cons.mp hj with rfl | hj
        · exact hlt.not_ge (lo t ⟨ht,h1,h3,hu⟩)
        · exact hlt.not_gt (hI i j (hi j hj) t₀ m₀.1 t ht)
      obtain ⟨l,z,h1,h2,h3,h4⟩ := split_strips hQ h hI hb hM hg ls (after t₁) hs o₁
        (hM t₁ m₁.2.2.2 m₁.2.2.1) fun t h1 h2 hu => by
          obtain ⟨j,hj,ht⟩ := hc t (h1a.trans h1) h2 hu
          rcases List.mem_cons.mp hj with rfl | hj
          · exact absurd (up t ⟨ht,h1a.trans h1,h2,hu⟩) (after_le_before.mp h1).not_ge
          · exact ⟨j,hj,ht⟩
      have hne : ∀ j ∈ l, j ≠ i := fun j hj => (hi j (h1.subset hj)).ne'
      have hz : l.map (Function.update z i (before t₀,after t₁)) = l.map z :=
        List.map_congr_left fun j hj => Function.update_of_ne (hne j hj) _ _
      refine ⟨i :: l,Function.update z i (before t₀,after t₁),h1.cons_cons i,?_,?_,?_⟩
      · rw [List.map_cons,Function.update_self,hz]
        exact ⟨m₀.2.1,(before_after t₀).le.trans (cyl_after h01),o₀,o₁,
          hg a t₀ ha ma m₀.2.2.2 m₀.2.1 m₀.2.2.1 hsame,h2⟩
      · rw [List.map_cons,Function.update_self,hz]
        exact h3
      · intro j hj
        rcases List.mem_cons.mp hj with rfl | hj
        · exact ⟨t₀,m₀.1,t₁,m₁.1,h01,Function.update_self ..,m₀.2.1,m₁.2.2.1,
            m₀.2.2.2,m₁.2.2.2,fun t ht h1 h2 hu => ⟨lo t ⟨ht,h1,h2,hu⟩,up t ⟨ht,h1,h2,hu⟩⟩⟩
        · obtain ⟨u₀,g0,u₁,g1,k1,k2,k3,k4,k5,k6,k7⟩ := h4 j hj
          exact ⟨u₀,g0,u₁,g1,k1,(Function.update_of_ne (hne j hj) _ _).trans k2,
            h1a.trans k3,k4,k5,k6,fun t ht _ h2 hu =>
              k7 t ht (after_le_before.mpr (hI i j (hi j (h1.subset hj)) t₁ m₁.1 t ht)) h2 hu⟩

end TetrominoDeposition.Sh.Upright.MatchPort
