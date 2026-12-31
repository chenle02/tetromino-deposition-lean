/-
Le Chen. Proof: a site of a path on either layer of an age is its site at
ordinary cuts as near as wanted, at times of a given dense set. Two cuts give three joined
paths.
-/
module

public import TetrominoDeposition.Cell.PhysicalModulusTarget
import TetrominoDeposition.Cell.PhysicalModulusCuts
import TetrominoDeposition.Cell.CutRoute
import TetrominoDeposition.Cell.JoinRoute
import TetrominoDeposition.Cell.StripPathUnique

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Mix.PathMotion

open Graphical Cell
open Cell.PhysicalModulus (modOrdCut_of_route)

variable {n : Counts} {bm : Bits} {s t r : Time} {cs : List ℤ} {x y q p p' : ℤ}

/-- A path has no step in a short time after the lower end of its window. -/
lemma route_right {b : Marks} {w : Set Time} (h : Route n b s y w cs x q) (hw : w ⊆ Ioi s) :
    ∃ d > s, ∀ a, s ≤ a → a < d → Route n b a y (w ∩ Ioi a) cs x q := by
  induction h with
  | stop no => exact ⟨s + 1, lt_add_one s, fun a _ _ => .stop fun v hv => no v hv.1⟩
  | @step y w u i g c rest x q hu fire hit last read _ ih =>
    obtain ⟨d, hd, hr⟩ := ih fun v hv => hv.1
    refine ⟨min d u, lt_min hd (hw hu), fun a hsa had => ?_⟩
    have hau := had.trans_le (min_le_right _ _)
    refine .step ⟨hu, hau⟩ fire hit (fun v hv => last v hv.1) read ?_
    have he : Ioo s u ∩ Ioi a = Ioo a u := by
      ext v
      exact ⟨fun hv => ⟨hv.2, hv.1.2⟩, fun hv => ⟨⟨hsa.trans_lt hv.1, hv.2⟩, hv.1⟩⟩
    rw [← he]
    exact hr a hsa (had.trans_le (min_le_left _ _))

/-- The site at an ordinary cut stays the same for a short time after the cut. -/
lemma cut_right (hsr : s ≤ r) (hrt : r < t) (h : modOrdCut n (marks bm) s t cs x y q r p) :
    ∃ d > r, ∀ a, r ≤ a → a < d → a ≤ t → modOrdCut n (marks bm) s t cs x y q a p := by
  obtain ⟨l, es, dB, dA, hl, he, rfl, rfl⟩ := h
  obtain ⟨d, hd, hr⟩ := route_right hl fun v hv => hv.1
  refine ⟨d, hd, fun a hra had hat => ?_⟩
  have h₁ := hr a hra had
  have hw : Ioc r t ∩ Ioi a = Ioc a t := by
    ext v
    exact ⟨fun hv => ⟨hv.2, hv.1.2⟩, fun hv => ⟨⟨hra.trans_lt hv.1, hv.2⟩, hv.1⟩⟩
  rw [hw] at h₁
  obtain ⟨z, l', es', dB', dA', hl', he', hcs, hq⟩ :=
    modOrdCut_of_route (hsr.trans hra) hat (join_route hsr hrt.le hl he)
  obtain ⟨rfl, -⟩ := StripPath.agree h₁ hl' hcs
  exact ⟨l', es', dB', dA', hl', he', hcs, hq⟩

/-- Two cuts of one path give three joined paths. -/
lemma three_cut {c c' : Time} (hs : s ≤ c) (hc : c ≤ c') (ht : c' ≤ t)
    (h : modOrdCut n (marks bm) s t cs x y q c p')
    (h' : modOrdCut n (marks bm) s t cs x y q c' p) :
    ∃ (l₁ l₂ l₃ : List ℤ) (q₁ q₂ q₃ : ℤ), q = q₁ + q₂ + q₃ ∧
      Route n (marks bm) s p' (Ioc s c) l₁ x q₁ ∧ Route n (marks bm) c p (Ioc c c') l₂ p' q₂ ∧
        Route n (marks bm) c' y (Ioc c' t) l₃ p q₃ := by
  obtain ⟨l, es, dB, dA, hl, he, rfl, rfl⟩ := h'
  obtain ⟨z, m, e, a, d, hm, hz, rfl, rfl⟩ := cut_route hs hc he
  obtain ⟨l', es', dB', dA', hl', -, hcs, -⟩ := h
  obtain ⟨rfl, -⟩ := StripPath.agree (join_route hc ht hl hm) hl'
    ((List.append_assoc _ _ _).trans hcs)
  exact ⟨e, m, l, a, d, dB, rfl, hz, hm, hl⟩

/-- Either layer at the time w + c₀ of a path on (w, w+D]: there are ordinary cuts with the same
site at times w + c with c in Q, as near as wanted. -/
theorem cut_near {w D c₀ : Time} {Q : Set Time} (hD : D ∈ Q)
    (hQ : ∀ a b : Time, a < b → ∃ c ∈ Q, a < c ∧ c < b) (h₀ : c₀ ≤ D) {b : Bool}
    (h : modCutPos n (marks bm) w (w+D) cs x y q (w+c₀) b p) {ε : Time} (hε : 0 < ε) :
    ∃ c ∈ Q, c ≤ D ∧ c ≤ c₀ + ε ∧ c₀ ≤ c + ε ∧ modOrdCut n (marks bm) w (w+D) cs x y q (w+c) p := by
  have ord : modOrdCut n (marks bm) w (w+D) cs x y q (w+c₀) p →
      ∃ c ∈ Q, c ≤ D ∧ c ≤ c₀ + ε ∧ c₀ ≤ c + ε ∧
        modOrdCut n (marks bm) w (w+D) cs x y q (w+c) p := by
    intro h
    rcases h₀.eq_or_lt with rfl | hlt
    · exact ⟨c₀, hD, le_rfl, le_self_add, le_self_add, h⟩
    · obtain ⟨d, hd, hr⟩ := cut_right le_self_add (add_lt_add_right hlt w) h
      obtain ⟨d', rfl⟩ := exists_add_of_le (le_self_add.trans hd.le)
      have hd' : c₀ < d' := lt_of_add_lt_add_left hd
      obtain ⟨c, hc, h₁, h₂⟩ := hQ c₀ (min (min d' D) (c₀ + ε))
        (lt_min (lt_min hd' hlt) (lt_add_of_pos_right _ hε))
      have h₃ := h₂.trans_le (min_le_left _ _)
      have h₄ := h₃.trans_le (min_le_right _ _)
      exact ⟨c, hc, h₄.le, (h₂.trans_le (min_le_right _ _)).le, h₁.le.trans le_self_add,
        hr _ (add_le_add_right h₁.le w) (add_lt_add_right (h₃.trans_le (min_le_left _ _)) w)
          (add_le_add_right h₄.le w)⟩
  cases b with
  | false => exact ord h
  | true =>
    rcases h with ⟨-, h⟩ | ⟨r₀, hr₀, hlt, hr⟩
    · exact ord h
    · obtain ⟨d, rfl⟩ := exists_add_of_le hr₀
      have hd : d < c₀ := lt_of_add_lt_add_left hlt
      obtain ⟨c, hc, h₁, h₂⟩ := hQ (max d (c₀ - ε)) c₀
        (max_lt hd (tsub_lt_self (bot_le.trans_lt hd) hε))
      exact ⟨c, hc, h₂.le.trans h₀, h₂.le.trans le_self_add,
        tsub_le_iff_right.1 ((le_max_right _ _).trans h₁.le),
        hr _ (add_le_add_right ((le_max_left _ _).trans h₁.le) w) (add_lt_add_right h₂ w)
          le_self_add⟩

end TetrominoDeposition.Mix.PathMotion
