/-
Le Chen. The wait count, part 2: a common optimal site at a cut is read by the finite words,
so the first change of colour comes by that cut. Book, Chapters 13 and 15.
-/
module

public import TetrominoDeposition.Cell.IncrementPricesShared
public import TetrominoDeposition.Cell.ChangeDetectionClosure

@[expose] public section
noncomputable section

open Set Filter

namespace TetrominoDeposition.Cell

open Graphical

namespace Competition

open IncrementPrices

variable {n : Counts} {B : Bits} {r t : Time} {u : ℝ} {y j : ℤ}

/-- One output: in every large box the search from y over (r, t] attains its
best total at a site through which a best path passes. The reward is the
profile read from the same box over (0, r]. -/
lemma through_read (hn : good n) (hr : r ≤ t) (h : Through n B u r t y j) :
    ∀ᶠ Λ : Finset ℤ in atTop, ∀ J K, schedule n Λ r t J → schedule n Λ 0 r K →
      let f := (letters B K).foldr readRow (initialLine u)
      search y 0 (letters B J) j + (f j : Value) =
        (((letters B J).foldr readRow f y : ℝ) : Value) := by
  obtain ⟨q,hq,he⟩ := h
  have hne : passage n (marks B) r t j y ≠ ⊥ := by rw [hq]; exact WithBot.coe_ne_bot
  obtain ⟨p,hp,cs,hc⟩ := optimal_weight hn hr hne
  have epq : p = q := WithBot.coe_injective (hp.symm.trans hq)
  subst epq
  filter_upwards [eventually_flow hn hr y, eventually_flow hn (bot_le : (0:Time) ≤ r) j,
    eventually_flow hn (bot_le : (0:Time) ≤ t) y] with Λ h₁ h₂ h₃ J K hJ hK f
  have hf : f = flow realStep (columns n Λ) (marks B) 0 (initialLine u) r :=
    hK.flow_eq hn B _
  have hfj : f j = flow realStep n (marks B) 0 (initialLine u) r j := by
    rw [hf]; exact (h₂ B _).symm
  have hx : (letters B J).foldr readRow f y =
      flow realStep n (marks B) 0 (initialLine u) t y := by
    rw [hJ.flow_eq hn B, hf]
    exact (congrFun (flow_comp reads_real (columns_good hn Λ) (marks B) _
      (bot_le : (0:Time) ≤ r) hr).symm y).trans (h₃ B _).symm
  have e₁ := evaluate_search (letters B J) y 0 f
  have e₂ := evaluate_search (letters B J) y 0 (bonus f j)
  rw [zero_add] at e₁ e₂
  refine (bonus_board e₁ e₂).2 ?_
  have hg := (profile_max (b:=marks B) (s:=r) (t:=t) (y:=y) hn (bonus f j)).2
    (mem_image_of_mem _ (show (cs,j,p) ∈ routes n (marks B) r t y from hc))
  rw [hJ.flow_eq hn B (bonus f j), ← h₁ B]
  refine le_trans (le_of_eq ?_) hg
  simp only [offer, bonus, ite_true]
  rw [hx, ← he, hfj]
  ring

/-- Both outputs: the finite words split at the cut are `together`. -/
lemma together_of_through (hn : good n) (hr : r ≤ t)
    (h₀ : Through n B u r t 0 j) (h₁ : Through n B u r t y j) :
    ∀ᶠ Λ : Finset ℤ in atTop, ∀ J K, schedule n Λ r t J → schedule n Λ 0 r K →
      together y u (letters B J) (letters B K) := by
  filter_upwards [through_read hn hr h₀, through_read hn hr h₁] with Λ g₀ g₁ J K hJ hK
  refine ⟨j,?_⟩
  rw [pair_entries]
  exact ⟨g₀ J K hJ hK, g₁ J K hJ hK⟩

/-- An early meeting forces the first change of colour among the launches
after the cut. -/
lemma turn_of_meeting (hn : good n) (hy : 1 ≤ y) (hr : r ≤ t) {R : Bits}
    (he : ancestor u r t ((n,B),R) 0 = ancestor u r t ((n,B),R) y) :
    ∀ᶠ Λ : Finset ℤ in atTop, ∀ J K, schedule n Λ r t J → schedule n Λ 0 r K →
      ∃ C z D, letters B J = C ++ z::D ∧ turns y u C z (D ++ letters B K) := by
  obtain ⟨j,h₀,h₁⟩ := shared_through hn hr he
  filter_upwards [together_of_through hn hr h₀ h₁] with Λ g J K hJ hK
  exact (commonTurn y hy u).1 _ _ (g J K hJ hK)

end Competition

end TetrominoDeposition.Cell
