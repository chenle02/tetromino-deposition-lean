/-
Le Chen. The wait count, part 2b: two launches of the reserved row soon after the change of
colour, with no ordinary launch at the two boundary sites in between, gain one. Book, Chapters
13 and 15.
-/
module

public import TetrominoDeposition.Cell.IncrementPricesRow
public import TetrominoDeposition.Cell.IncrementPricesTurn
public import TetrominoDeposition.Cell.BoxExitTarget

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Cell

open Graphical

namespace Competition

open IncrementPrices
open scoped Classical

variable {n : Counts} {B : Bits} {s t Δ : Time} {y k c d : ℤ} {b : ℝ}
  {L : ℕ} [NeZero L] {Λ : Finset ℤ} {U V J : List Key} {z : Key}

/-- Launches at the site c are read as those of the extra clock. -/
def tag (c : ℤ) (B : Bits) (z : Key) : Launch := (if z.1 < c then some z.1 else none,B z)

/-- The box word is the time-ordered schedule of all its rows, with the last
row read as the extra clock. -/
lemma supplied_tag (hn : regular n) (B : Bits) (d : ℤ) (L : ℕ) [NeZero L] (t : Time) :
    ∃ J, schedule n (Finset.Ico d (d+L)) 0 t J ∧
      supplied d L n B t = J.map (tag (d+L-1) B) := by
  obtain ⟨J,hJ,e⟩ := ((pairedWords.{0} d L t).1 n hn B).1
  refine ⟨J,hJ,?_⟩
  let f : Letter → Launch := fun z => (if z.1 < d+L-1 then some z.1 else none,z.2)
  have h₁ : supplied d L n B t = (raw d L n B t).map f := by
    rw [supplied, raw, List.map_map]
    refine List.map_congr_left fun z _ => ?_
    change ((if z.1.val+1 < L then some (d+z.1.val) else none),z.2) =
      ((if d+(z.1.val:ℤ) < d+L-1 then some (d+(z.1.val:ℤ)) else none),z.2)
    congr 1
    refine if_congr ?_ rfl rfl
    omega
  rw [h₁, ← e, letters, List.map_map]
  rfl

/-- Two launches of the reserved row in the window before the time of z,
and no launch at k or k+1 of another row in that window, give `room`. -/
lemma room_of_pair (hn : regular n) (hJ : schedule n Λ 0 t (U ++ z::V)) (hc : c ∈ Λ)
    (hz : z.1 < c) (hp : pairIn Δ (stamp n t z) (n c,siteBits B c))
    (hw : ∀ p ∈ V, p.1 < c → p.1 = k ∨ p.1 = k+1 → stamp n t p ≤ stamp n t z - Δ) :
    room k (V.map (tag c B)) := by
  let s := stamp n t z
  let a := n c (s-Δ)
  have hs : s ≤ t := arrival_horizon _ _ _ _
  have hm : Monotone (n c) := (hn c).2.1
  have h₂ : n c s = a + 2 := hp.1
  have hb : B (c,a) = true := hp.2
  have hat : a + 2 ≤ n c t := h₂ ▸ hm hs
  have hord := List.pairwise_append.1 hJ.2
  have hzV := List.pairwise_cons.1 hord.2.1
  -- a launch of row c with index a or a+1 lies strictly inside the window
  have key : ∀ i, a ≤ i → i < a + 2 → (c,i) ∈ V ∧ s - Δ < stamp n t (c,i) := by
    intro i h₀ h₁
    have hi : i < n c t := h₁.trans_le hat
    have hin : ((c,i) : Key) ∈ U ++ z::V := (hJ.1 _).2 ⟨hc,by
      change n c 0 ≤ i; rw [(hn c).1]; exact Nat.zero_le _,hi⟩
    have hle : stamp n t (c,i) ≤ s := arrival_le (t:=t) hm (h₁.trans_eq h₂.symm)
    have hne : ((c,i) : Key) ≠ z := fun e => hz.ne (by rw [← e])
    refine ⟨?_,before_arrival hn hi h₀⟩
    rcases List.mem_append.1 hin with hu|hv
    · exact absurd hle (not_le.2 (hord.2.2 _ hu z List.mem_cons_self))
    · exact (List.mem_cons.1 hv).resolve_left hne
  obtain ⟨m₁,l₁⟩ := key (a+1) (Nat.le_succ a) (by omega)
  obtain ⟨m₀,l₀⟩ := key a le_rfl (by omega)
  obtain ⟨X,Y,hV⟩ := List.append_of_mem m₁
  have horder : stamp n t (c,a) < stamp n t (c,a+1) :=
    arrival_order hn (Nat.lt_succ_self a) (by omega : a+1 < n c t)
  have hVp := hzV.2
  rw [hV] at hVp m₀
  have hX := List.pairwise_append.1 hVp
  have m₀' : ((c,a) : Key) ∈ Y := by
    rcases List.mem_append.1 m₀ with hx|hy
    · exact absurd horder (not_lt.2 (hX.2.2 _ hx _ List.mem_cons_self).le)
    · refine (List.mem_cons.1 hy).resolve_left fun e => ?_
      have := congrArg Prod.snd e
      simp at this
  obtain ⟨Z,D,hY⟩ := List.append_of_mem m₀'
  refine ⟨X.map (tag c B),Z.map (tag c B),D.map (tag c B),B (c,a+1),?_,?_⟩
  · rw [hV, hY]
    simp only [List.map_append, List.map_cons, tag, lt_irrefl, ite_false, hb]
  · have late : ∀ p ∈ X ++ Z, p ∈ V ∧ s - Δ < stamp n t p := by
      intro p hp'
      have hYp := (List.pairwise_cons.1 hX.2.1).2
      rw [hY] at hYp
      rcases List.mem_append.1 hp' with hx|hz'
      · exact ⟨by rw [hV]; exact List.mem_append_left _ hx,
          l₁.trans (hX.2.2 _ hx _ List.mem_cons_self)⟩
      · exact ⟨by rw [hV, hY]; simp [hz'],
          l₀.trans ((List.pairwise_append.1 hYp).2.2 _ hz' _ List.mem_cons_self)⟩
    intro q hq
    rw [← List.map_append] at hq
    obtain ⟨p,hp',rfl⟩ := List.mem_map.1 hq
    obtain ⟨hpV,hlt⟩ := late p hp'
    by_cases hpc : p.1 < c
    · have : ¬ (p.1 = k ∨ p.1 = k+1) := fun h => (hw p hpV hpc h).not_gt hlt
      simp only [tag, hpc, ite_true, ne_eq, Option.some.injEq]
      exact not_or.1 this
    · simp [tag, hpc]

/-- The gain of one at an integer tie. The first change of colour is at the
ordinary launch z, and k is the last left site just after it. -/
theorem gain_of_pair (hn : regular n) (hy : 1 ≤ y)
    (hJ : schedule n Λ 0 t (U ++ z::V)) (hc : c ∈ Λ) (hz : z.1 < c)
    (ht : turns y 0 (keepOrdinary (U.map (tag c B))) (z.1,B z) (keepOrdinary (V.map (tag c B))))
    (htie : (keepOrdinary ((U ++ z::V).map (tag c B))).foldr readRow (fun j => 0*(j:ℝ)) 0 =
      (keepOrdinary ((U ++ z::V).map (tag c B))).foldr readRow (fun j => 0*(j:ℝ)) y + b)
    (hp : pairIn Δ (stamp n t z) (n c,siteBits B c))
    (hw : let k := (ordinaryRun y (b-0*y) (keepOrdinary (U.map (tag c B)) ++ [(z.1,B z)])).cut
      ∀ p ∈ V, p.1 < c → p.1 = k ∨ p.1 = k+1 → stamp n t p ≤ stamp n t z - Δ) :
    let W := (U ++ z::V).map (tag c B)
    1 ≤ priced (y+1) 0 b (lineWord (runPair y 0 b) W) - priced y 0 b (keepOrdinary W) := by
  intro W
  have hr := room_of_pair hn hJ hc hz hp hw
  have eW : W = U.map (tag c B) ++ (some z.1,B z) :: V.map (tag c B) := by
    simp only [W, List.map_append, List.map_cons, tag, hz, ite_true]
  have eK : keepOrdinary W = keepOrdinary (U.map (tag c B)) ++
      (z.1,B z) :: keepOrdinary (V.map (tag c B)) := by
    rw [eW, keepOrdinary, List.filterMap_append]; rfl
  have g := physical_gain hy ht b
  dsimp only at g
  rw [← eK] at g
  change (keepOrdinary W).foldr readRow (fun j => 0*(j:ℝ)) 0 =
    (keepOrdinary W).foldr readRow (fun j => 0*(j:ℝ)) y + b at htie
  have e : (keepOrdinary W).foldr readRow (fun j => 0*(j:ℝ)) y - 0*(y:ℝ) + b =
      (keepOrdinary W).foldr readRow (fun j => 0*(j:ℝ)) 0 := by rw [htie]; ring
  obtain ⟨g₁,g₂⟩ := g e.ge (by rw [e]; linarith) le_rfl (fun _ => rfl) hr
  rw [← eW] at g₁ g₂
  rw [g₁, e]
  linarith

end Competition

end TetrominoDeposition.Cell
