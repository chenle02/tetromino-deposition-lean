/-
Le Chen. Unit (iii) AffineTails: between ring times that can
cover the sites of a route, `Route` and hence `passage` do not change with the
left endpoint `a` of the window `(a, s]`. Uses `cover` facts (`footprint_range`,
`readers_range`), with a budget `m` on route length giving radius `4m`.
-/
module

public import TetrominoDeposition.Speed.AffineTails.ChainIndep
public import TetrominoDeposition.Graphical.Cover
public import TetrominoDeposition.Graphical.Catalogue

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open TetrominoDeposition.Graphical TetrominoDeposition.Cell

namespace TetrominoDeposition.Speed
namespace AffineTails

set_option linter.unusedSectionVars false

/-- Relation between two left endpoints and window sets at radius `r` around the
current site `x`. -/
def RouteWinRel (n : Counts) (b : Marks) (s1 s2 : Time) (w1 w2 : Set Time) (r x : ℤ) : Prop :=
  0 ≤ r ∧ s1 ≤ s2 ∧ w1 ⊆ Ioi s1 ∧ w2 ⊆ Ioi s2 ∧
  (∀ v : Time, s2 < v → (v ∈ w1 ↔ v ∈ w2)) ∧
  (∀ v ∈ w1, Ioo s1 v ⊆ w1) ∧
  (∀ x' : ℤ, |x' - x| ≤ r → ∀ v ∈ w1, v ≤ s2 → ¬ cover n b x' v)

lemma routeWinRel_mono_r {n : Counts} {b : Marks} {s1 s2 : Time} {w1 w2 : Set Time} {r r' x : ℤ}
    (h : RouteWinRel n b s1 s2 w1 w2 r' x) (hrr : r ≤ r') (hr : 0 ≤ r) :
    RouteWinRel n b s1 s2 w1 w2 r x := by
  obtain ⟨-, hss, hw1, hw2, hag, hdown, hno⟩ := h
  refine ⟨hr, hss, hw1, hw2, hag, hdown, ?_⟩
  intro x' hx' v hv hvs2
  exact hno x' (le_trans hx' hrr) v hv hvs2

lemma route_right_of_left {n : Counts} {b : Marks} (s1 s2 : Time) :
    ∀ {x w1 cs y q} (_h : Route n b s1 x w1 cs y q) {w2 : Set Time} {m : ℕ},
      cs.length ≤ m → RouteWinRel n b s1 s2 w1 w2 (4 * (m : ℤ)) x →
      Route n b s2 x w2 cs y q := by
  intro x w1 cs y q h
  induction h with
  | @stop x w no =>
      intro w2 m hlen hrel
      apply Route.stop
      intro v hv2 hcov
      obtain ⟨hr0, hss, hw1sub, hw2sub, hagree, hdown, hno⟩ := hrel
      have hsv2 : s2 < v := hw2sub hv2
      exact no v ((hagree v hsv2).mpr hv2) hcov
  | @step x w u a g c rest y' z hu fire hit last read tail ih =>
      intro w2 m hlen hrel
      obtain ⟨hr0, hss, hw1sub, hw2sub, hagree, hdown, hno⟩ := hrel
      have hxself : |x - x| ≤ 4 * (m : ℤ) := by
        rw [sub_self, abs_zero]
        positivity
      have hcov : cover n b x u := ⟨a, g, fire, hit⟩
      have hs2u : s2 < u := by
        by_contra hle
        have hule : u ≤ s2 := le_of_not_gt hle
        exact hno x hxself u hu hule hcov
      have hu2 : u ∈ w2 := (hagree u hs2u).mp hu
      have hm1 : 1 ≤ m := by
        simp only [List.length_cons] at hlen
        omega
      have hrestlen : rest.length ≤ m - 1 := by
        simp only [List.length_cons] at hlen
        omega
      have hcast : ((m - 1 : ℕ) : ℤ) + 1 = (m : ℤ) := by
        exact_mod_cast Nat.sub_add_cancel hm1
      have hnode_next : |(a + c) - x| ≤ 4 := by
        have hfp := Finset.mem_Icc.mp (footprint_range g (x - a) hit)
        have hrd := Finset.mem_Icc.mp (readers_range read)
        rw [abs_le]
        omega
      have hrel_tail : RouteWinRel n b s1 s2 (Ioo s1 u) (Ioo s2 u) (4 * ((m - 1 : ℕ) : ℤ)) (a + c) := by
        refine ⟨by positivity, hss, (fun v hv => hv.1), (fun v hv => hv.1), ?_, ?_, ?_⟩
        · intro v hsv
          constructor
          · intro hv
            exact ⟨hsv, hv.2⟩
          · intro hv
            exact ⟨hss.trans_lt hsv, hv.2⟩
        · intro v hv z hz
          exact ⟨hz.1, lt_trans hz.2 hv.2⟩
        · intro x' hx' v hv hvs2
          have hv_in : v ∈ Ioo s1 u := hv
          have hv1 : v ∈ w := hdown u hu hv_in
          apply hno x' _ v hv1 hvs2
          have hxdiff : |x' - x| ≤ |x' - (a + c)| + |(a + c) - x| := by
            have e : x' - x = (x' - (a + c)) + ((a + c) - x) := by ring
            rw [e]
            exact abs_add_le _ _
          have h1 : |x' - (a + c)| ≤ 4 * ((m - 1 : ℕ) : ℤ) := hx'
          have h2 : 4 * ((m - 1 : ℕ) : ℤ) + 4 = 4 * (m : ℤ) := by linarith [hcast]
          linarith
      apply Route.step hu2 fire hit _ read (ih (w2 := Ioo s2 u) (m := m - 1) hrestlen hrel_tail)
      intro v hv2 hcovv
      have hsv2 : s2 < v := hw2sub hv2
      have hv1 : v ∈ w := (hagree v hsv2).mpr hv2
      exact last v hv1 hcovv

lemma route_left_of_right {n : Counts} {b : Marks} (s1 s2 : Time) :
    ∀ {x w2 cs y q} (_h : Route n b s2 x w2 cs y q) {w1 : Set Time} {m : ℕ},
      cs.length ≤ m → RouteWinRel n b s1 s2 w1 w2 (4 * (m : ℤ)) x →
      Route n b s1 x w1 cs y q := by
  intro x w2 cs y q h
  induction h with
  | @stop x wsrc no =>
      intro wdst m hlen hrel
      apply Route.stop
      intro v hv1 hcov
      obtain ⟨hr0, hss, hw1sub, hw2sub, hagree, hdown, hno⟩ := hrel
      by_cases hvs2 : v ≤ s2
      · exact hno x (by rw [sub_self, abs_zero]; positivity) v hv1 hvs2 hcov
      · exact no v ((hagree v (lt_of_not_ge hvs2)).mp hv1) hcov
  | @step x wsrc u a g c rest y' z hu fire hit last read tail ih =>
      intro wdst m hlen hrel
      obtain ⟨hr0, hss, hw1sub, hw2sub, hagree, hdown, hno⟩ := hrel
      have hs2u : s2 < u := hw2sub hu
      have hu1 : u ∈ wdst := (hagree u hs2u).mpr hu
      have hm1 : 1 ≤ m := by
        simp only [List.length_cons] at hlen
        omega
      have hrestlen : rest.length ≤ m - 1 := by
        simp only [List.length_cons] at hlen
        omega
      have hcast : ((m - 1 : ℕ) : ℤ) + 1 = (m : ℤ) := by
        exact_mod_cast Nat.sub_add_cancel hm1
      have hnode_next : |(a + c) - x| ≤ 4 := by
        have hfp := Finset.mem_Icc.mp (footprint_range g (x - a) hit)
        have hrd := Finset.mem_Icc.mp (readers_range read)
        rw [abs_le]
        omega
      have hrel_tail : RouteWinRel n b s1 s2 (Ioo s1 u) (Ioo s2 u) (4 * ((m - 1 : ℕ) : ℤ)) (a + c) := by
        refine ⟨by positivity, hss, (fun v hv => hv.1), (fun v hv => hv.1), ?_, ?_, ?_⟩
        · intro v hsv
          constructor
          · intro hv
            exact ⟨hsv, hv.2⟩
          · intro hv
            exact ⟨hss.trans_lt hsv, hv.2⟩
        · intro v hv z hz
          exact ⟨hz.1, lt_trans hz.2 hv.2⟩
        · intro x' hx' v hv hvs2
          have hv1 : v ∈ Ioo s1 u := hv
          apply hno x' _ v (hdown u hu1 hv1) hvs2
          have hxdiff : |x' - x| ≤ |x' - (a + c)| + |(a + c) - x| := by
            have e : x' - x = (x' - (a + c)) + ((a + c) - x) := by ring
            rw [e]
            exact abs_add_le _ _
          have h1 : |x' - (a + c)| ≤ 4 * ((m - 1 : ℕ) : ℤ) := hx'
          have h2 : 4 * ((m - 1 : ℕ) : ℤ) + 4 = 4 * (m : ℤ) := by linarith [hcast]
          linarith
      apply Route.step hu1 fire hit _ read (ih (w1 := Ioo s1 u) (m := m - 1) hrestlen hrel_tail)
      intro v hv1 hcovv
      by_cases hvs2 : v ≤ s2
      · exact (hno x (by rw [sub_self, abs_zero]; positivity) v hv1 hvs2 hcovv).elim
      · have hv2 : v ∈ wsrc := (hagree v (lt_of_not_ge hvs2)).mp hv1
        exact last v hv2 hcovv

lemma route_iff_of_rel {n : Counts} {b : Marks} (s1 s2 : Time) (w1 w2 : Set Time)
    {m : ℕ} (_hm : 0 ≤ m) (cs : List ℤ) (x y q : ℤ) (hlen : cs.length ≤ m)
    (hrel : RouteWinRel n b s1 s2 w1 w2 (4 * (m : ℤ)) x) :
    Route n b s1 x w1 cs y q ↔ Route n b s2 x w2 cs y q :=
  ⟨fun h => route_right_of_left s1 s2 h hlen hrel,
   fun h => route_left_of_right s1 s2 h hlen hrel⟩

end AffineTails
end TetrominoDeposition.Speed
