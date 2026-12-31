/-
Le Chen. The least costs along a tube exist, for every regular record. In a finite set of
sites there are finitely many launches in a bounded time, so rewards are bounded. Book,
Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Lines.Levels
public import TetrominoDeposition.Shells.Lines.Older
public import TetrominoDeposition.Shells.Lines.Finish

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Shells.Lines

open Cell (AxisZ Tag)
open GainLinks (Links)
open Variables (atSite atSite_finite)

variable {X : AxisZ} {a s v : ℝ} {J : ℕ → Set ℤ}

/-- One bound for the rewards of all paths in a finite set of sites. -/
theorem reward_bound (hx : RegularAxis X) {W : Set ℤ} (hW : W.Finite) (c d : Layer) :
    ∃ B : ℤ, ∀ p : History, p.Valid X none → c ≤ p.first → p.last ≤ d → p.Confined none W →
      p.reward ≤ B := by
  classical
  have hU : (⋃ i ∈ W, atSite X c d i).Finite := hW.biUnion fun i _ => atSite_finite hx c d i
  refine ⟨(hU.toFinset.image after).card,fun p hp hc hd hj => ?_⟩
  have h₁ : p.reward ≤ p.steps.length := (Variables.list_bound (L := p.steps)
    (fun e he => (hp.2.2.2.2.1 e he).1) 0 0).2.2
  have hn : (p.steps.map Decision.post).Nodup := by
    refine (List.pairwise_map.mpr hp.2.2.2.1).imp ?_
    exact fun h => ne_of_lt h
  have h₂ : p.steps.length ≤ (hU.toFinset.image after).card := by
    rw [← List.length_map (f := Decision.post),← List.toFinset_card_of_nodup hn]
    refine Finset.card_le_card fun l hl => ?_
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hl)
    obtain ⟨-,hu,b,hb,hr⟩ := hp.2.2.2.2.1 e he
    obtain ⟨t,g,ht,rfl,hpost,-⟩ := Diameter.splice_required.mp hr
    rw [hpost] at hu ⊢
    refine Finset.mem_image.mpr ⟨t,hU.mem_toFinset.mpr ?_,rfl⟩
    refine mem_biUnion (hj (before t) ⟨.inl rfl,hb,
      (Diameter.splice_before_lt_after t).le.trans hu⟩) ?_
    exact ⟨hc.trans hb,hu.trans hd,g,ht⟩
  exact h₁.trans (by exact_mod_cast h₂)

/-- In a tube with finitely many sites the rewards that are reached are bounded. -/
theorem reach_bound (hx : RegularAxis X) (cut : Cutting X) (hs : 0 < s) {n : ℕ}
    (hJ : ∀ m < n, (J m).Finite) (x₀ y : ℤ) :
    ∃ B : ℤ, ∀ i, Reach a s v J x₀ n y i X → i ≤ B := by
  cases n with
  | zero => exact ⟨0,fun i h => h.2⟩
  | succ n =>
    have hW : (⋃ m ∈ Iio (n+1), J m).Finite := (finite_Iio (n+1)).biUnion fun m hm => hJ m hm
    obtain ⟨B,hB⟩ := reward_bound hx hW (before a) (before (a+((n+1:ℕ):ℝ)*s))
    refine ⟨B,fun i h => ?_⟩
    obtain ⟨p,hp,-,-,hi⟩ := (reach_iff cut hs.le).mp h
    refine hi.trans (hB p hp.1.1 hp.1.2.1.symm.le hp.1.2.2.le fun c hc => ?_)
    have he : a+((n+1:ℕ):ℝ)*s = a+n*s+s := by push_cast; ring
    obtain ⟨m,hm,h₁,h₂⟩ := layer_panel (n := n) hs hc.1 (hp.1.2.1.symm.trans_le hc.2.1)
      (hc.2.2.trans_eq (hp.1.2.2.trans (congrArg before he)))
    exact mem_biUnion (Nat.lt_succ_of_le hm) (hp.2 m (Nat.lt_succ_of_le hm) c hc h₁ h₂)

/-- When consecutive sites are connected in the tube, all least costs exist. -/
theorem best_all (hx : RegularAxis X) (cut : Cutting X) (hs : 0 < s) {K : ℕ} {y : ℕ → ℤ}
    (hJ : ∀ m < K, (J m).Finite)
    (h : ∀ m < K, ∃ c, Links (a+m*s) s v c {y m} {y (m+1)} (J m) X) :
    ∃ k : ℕ → ℤ, ∀ j ≤ K, Best a s v J (y 0) j (y j) (k j) X := by
  have reach : ∀ j ≤ K, ∃ i, Reach a s v J (y 0) j (y j) i X := by
    intro j
    induction j with
    | zero => exact fun _ => ⟨0,rfl,le_rfl⟩
    | succ j ih =>
      intro hj
      obtain ⟨i,hi⟩ := ih (Nat.le_of_succ_le hj)
      obtain ⟨c,hc⟩ := h j hj
      refine ⟨i+⌊v*s-c⌋,y j,i,hi,fun x hx z hz => ?_⟩
      obtain ⟨p,hp,h₁,h₂,h₃⟩ := hc x hx z hz
      refine ⟨p,hp,h₁,h₂,h₃.trans ?_⟩
      have := Int.floor_le (v*s-c)
      push_cast
      linarith
  have best : ∀ j, ∃ k, j ≤ K → Best a s v J (y 0) j (y j) k X := by
    intro j
    by_cases hj : j ≤ K
    · obtain ⟨i,hi⟩ := reach j hj
      obtain ⟨B,hB⟩ := reach_bound (v := v) hx cut hs (fun m hm => hJ m (hm.trans_le hj)) (y 0) (y j)
      obtain ⟨k,hk⟩ := best_exists hi hB
      exact ⟨k,fun _ => hk⟩
    · exact ⟨0,fun h => (hj h).elim⟩
  choose k hk using best
  exact ⟨k,hk⟩

/-- A tube has finitely many sites. -/
theorem window_finite (y w : ℝ) : (siteWindow y w).Finite := by
  refine (finite_Icc (⌈y-w⌉) (⌊y+w⌋)).subset fun i hi => ?_
  have h := abs_le.mp (show |(i:ℝ)-y| ≤ w from hi)
  exact ⟨Int.ceil_le.mpr (by linarith),Int.le_floor.mpr (by linarith)⟩

end TetrominoDeposition.Shells.Lines
