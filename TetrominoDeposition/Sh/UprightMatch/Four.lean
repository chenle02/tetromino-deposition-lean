/-
Le Chen. T:sh-order, I14b, I14c. The bar form of Exchange/MatchFour.
-/
module

public import TetrominoDeposition.Sh.UprightMatch.Defs
public import TetrominoDeposition.Sh.UprightMatch.Used
public import TetrominoDeposition.Shells.Variables.Paths

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Set

namespace TetrominoDeposition.Sh.Upright.MatchPort

open Exchange Exchange.Match

open Cell (AxisZ Tag)
open Shells Shells.Variables Shells.PassageAgreement

variable {X Y : AxisZ} {o : ZeroOption} {p : History} {a b : Layer} {Q : Set (ℝ × Tag)}

/-- A portion of a path, possibly with the option, is a path of the other field. -/
lemma portion_any (hc : Cutting X) (hp : p.Valid X o) (ha : p.On o a) (hb : p.On o b)
    (hab : a ≤ b) (h : SeesSame X Y p a b) :
    Endpoints Y o a b (p.site a) (p.site b) (p.restrict a b) := by
  refine persist_ends (cut_endpoints hc hp ha hb hab) fun t h1 h2 e => ?_
  have h3 : before t ≤ b := (Diameter.splice_before_lt_after t).le.trans h2
  rw [cut_site hc hp ha hb ⟨h1,h3⟩]
  exact h t h1 h2 e

lemma lastEnd_mem {ι : Type} (z : ι → Layer × Layer) :
    ∀ (l : List ι) (a : Layer), lastEnd a (l.map z) = a ∨
      ∃ i ∈ l, lastEnd a (l.map z) = (z i).2
  | [], _ => .inl rfl
  | i :: l, _ => .inr <| by
      rcases lastEnd_mem z l (z i).2 with h | ⟨j,hj,h⟩
      · exact ⟨i,List.mem_cons_self ..,h⟩
      · exact ⟨j,List.mem_cons_of_mem _ hj,h⟩

/-- Every large saving uses all four strips. Here p is a path of the changed field Y from
the first mark a on, and test 1 is that of the field X before the change. The bounds of
the prefix (h1), of a suffix without additions (he) and of a portion in one strip (hs')
are those of `prefix_low`, `suffix_low` and P:tt-lines. All used launches of a strip lie
between the two layers given. -/
theorem all_four (hY : Cutting Y) (hp : p.Valid Y o) (hQ : Q.Finite)
    (h : ∀ t z, Launch Y t z ↔ Launch X t z ∨ (t,z) ∈ Q) {I : Fin 4 → Set ℝ}
    (hI : ∀ i j, i < j → ∀ t ∈ I i, ∀ u ∈ I j, t < u)
    {v ρ W B T K A L c δ η g m κ d H : ℝ} {s : Fin 4 → ℝ}
    (hin : ∀ q ∈ Q, (∃ i, q.1 ∈ I i) ∧ |q.1| ≤ T*ρ ∧ |(q.2.1:ℝ)| ≤ K*W)
    (hT : Swaps.BoundedPaths X o v ρ W B T K A L δ η) (hL : L ≤ c) (hB : 0 < B) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (ha : p.On o a) (na : nearTime (T*ρ) a)
    (h1 : m - κ - c*B ≤ (cost v (p.restrict p.first a)) - g)
    (he : ∀ e, p.On o e → (e = a ∨ ∃ t, Used Q p t ∧ e = after t) →
      SeesSame Y X p e p.last → κ - c*B ≤ (cost v (p.restrict e p.last)))
    (hs : ∀ i, 10*H ≤ s i)
    (hs' : ∀ i, ∀ t₀ ∈ I i, ∀ t₁ ∈ I i, t₀ ≤ t₁ → p.On o (before t₀) → p.On o (after t₁) →
      Used Q p t₀ → (-d - s i)*B ≤ (cost v (p.restrict (before t₀) (after t₁))))
    (hV : (cost v p) - g ≤ m - (∑ i, s i - 1)*B) (hH : 1+6*c+4*d < H) :
    ∀ i, ∃ t₀ ∈ I i, ∃ t₁ ∈ I i, t₀ ≤ t₁ ∧ a ≤ before t₀ ∧ p.On o (before t₀) ∧
      p.On o (after t₁) ∧ Used Q p t₀ ∧ Used Q p t₁ ∧
      (∀ t ∈ I i, a ≤ before t → after t ≤ p.last → Used Q p t → t ∈ Icc t₀ t₁) ∧
      (cost v (p.restrict (before t₀) (after t₁))) ≤ (H - s i)*B := by
  have near {t} (hu : Used Q p t) : |t| ≤ T*ρ ∧ |(p.site (before t):ℝ)| ≤ K*W := by
    obtain ⟨e,hq⟩ := hu
    exact (hin _ hq).2
  obtain ⟨l,z,l1,l2,l3,l4⟩ := split_strips (C := c*B) (v := v) (Mark := nearTime (T*ρ))
    hQ h hI (on_last hp) (fun t hu _ => (near hu).1)
    (fun e t oe ne hu h2 h3 hsame => by
      have ot := (used_on oe (on_last hp) h2 h3).1
      have hq := portion_any hY hp oe ot h2 hsame
      refine (neg_le_neg (mul_le_mul_of_nonneg_right hL hB.le)).trans
        (hT _ hq.1.1 ?_ ?_ (.inr ?_)).1
      · exact ne
      · exact (near hu).1
      · rw [hq.2.2]
        exact (near hu).2)
    (List.finRange 4) a (List.pairwise_lt_finRange 4) ha na
    fun t _ _ ⟨e,hq⟩ => (hin _ hq).1.imp fun i hi => ⟨List.mem_finRange i,hi⟩
  have hend : κ - c*B ≤ (cost v (p.restrict (lastEnd a (l.map z)) p.last)) := by
    rcases lastEnd_mem z l a with h5 | ⟨i,hi,h5⟩
    · rw [h5] at l3 ⊢
      exact he a ha (.inl rfl) l3
    · obtain ⟨t₀,_,t₁,_,_,k2,k3,k4,_,k6,_⟩ := l4 i hi
      rw [h5,k2] at l3 ⊢
      have k8 : a ≤ before t₁ := by
        have : before t₀ ≤ before t₁ := Interior.cyl_before ‹t₀ ≤ t₁›
        exact k3.trans this
      exact he _ (used_on ha (on_last hp) k8 k4).2 (.inr ⟨t₁,k6,rfl⟩) l3
  have hon : ∀ i ∈ l, ∃ t₀ ∈ I i, ∃ t₁ ∈ I i, t₀ ≤ t₁ ∧ z i = (before t₀,after t₁) ∧
      a ≤ before t₀ ∧ p.On o (before t₀) ∧ p.On o (after t₁) ∧ Used Q p t₀ ∧ Used Q p t₁ ∧
      ∀ t ∈ I i, a ≤ before t → after t ≤ p.last → Used Q p t → t ∈ Icc t₀ t₁ := by
    intro i hi
    obtain ⟨t₀,i0,t₁,i1,k1,k2,k3,k4,k5,k6,k7⟩ := l4 i hi
    have k8 := k3.trans (Interior.cyl_before k1)
    have k9 := (Interior.cyl_after k1).trans k4
    exact ⟨t₀,i0,t₁,i1,k1,k2,k3,(used_on ha (on_last hp) k3 k9).1,
      (used_on ha (on_last hp) k8 k4).2,k5,k6,k7⟩
  obtain ⟨hF,hcost⟩ := strips_used hY hp (l1.nodup (List.nodup_finRange 4)) rfl z hB hc hd
    ha h1 l2 hend hs (fun i hi => by
      obtain ⟨t₀,i0,t₁,i1,k1,k2,_,k4,k5,k6,_⟩ := hon i (List.mem_toFinset.mp hi)
      rw [k2]
      exact hs' i t₀ i0 t₁ i1 k1 k4 k5 k6) hV hH
  intro i
  obtain ⟨t₀,i0,t₁,i1,k1,k2,k3,k4,k5,k6,k7,k8⟩ :=
    hon i (List.mem_toFinset.mp (hF ▸ Finset.mem_univ i))
  have h6 := hcost i
  rw [k2] at h6
  exact ⟨t₀,i0,t₁,i1,k1,k3,k4,k5,k6,k7,k8,h6⟩

end TetrominoDeposition.Sh.Upright.MatchPort
