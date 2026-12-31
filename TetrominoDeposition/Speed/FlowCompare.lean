/-
Le Chen. Two initial profiles that differ by at most M within the cell search extent of a site
give flows at that site differing by at most M (I7, step (b)). The winning route of either
profile starts within the extent. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Speed.FlowGrowth

@[expose] public section
noncomputable section

open Set Function
open scoped NNReal

namespace TetrominoDeposition.Speed

open Graphical Cell

variable {n : Counts} {b : Bits}

/-- The winning start of the flow at y lies within the search extent. -/
lemma winner_near (hn : good n) (hd : exactDepth n) (h : Profile ℝ) {r t : Time}
    (hrt : r ≤ t) (y : ℤ) :
    ∃ x q : ℤ, |x - y| ≤ (depthAt n t y : ℤ) ∧ passage n (marks b) 0 r x y = ↑q ∧
      flowOf n b h r y = h x + (q : ℝ) := by
  obtain ⟨x, q, hp, hf⟩ := winner (b := marks b) hn (zero_le : (0:Time) ≤ r) h y
  obtain ⟨cs, hroute⟩ := ((passage_coe hn (zero_le : (0:Time) ≤ r)).mp hp).1
  obtain ⟨hs, hxy, hq0, hql⟩ := ((route_bounds _ _ _ _ _ _ _ _ hroute).2.2 .output).2 b rfl
  have hseek : seek .output n {0} {-1,0,1} 0 t y cs.length :=
    series_mono hs (Ioc_subset_Ioc_right hrt)
  have hlen : cs.length ≤ depthAt n t y :=
    (hd .output {0} {-1,0,1} 0 t (zero_le : (0:Time) ≤ t) y cs.length).mp hseek
  exact ⟨x, q, hxy.trans (by exact_mod_cast hlen), hp, hf⟩

lemma flow_le_of_near (hn : good n) (hd : exactDepth n) (h h' : Profile ℝ) {r t : Time}
    (hrt : r ≤ t) (y : ℤ) {M : ℝ}
    (hM : ∀ x : ℤ, |x - y| ≤ (depthAt n t y : ℤ) → |h x - h' x| ≤ M) :
    flowOf n b h r y ≤ flowOf n b h' r y + M := by
  obtain ⟨x, q, hx, hp, hf⟩ := winner_near (b := b) hn hd h hrt y
  have hle := score_le (b := marks b) hn (zero_le : (0:Time) ≤ r) h' hp
  have := (abs_le.mp (hM x hx)).2
  change flow realStep n (marks b) 0 h' r y ≥ _ at hle
  rw [hf]
  change _ ≤ flow realStep n (marks b) 0 h' r y + M
  linarith

/-- The flows at y differ by at most the largest initial difference within the extent. -/
theorem flow_compare (hn : good n) (hd : exactDepth n) (h h' : Profile ℝ) {r t : Time}
    (hrt : r ≤ t) (y : ℤ) {M : ℝ}
    (hM : ∀ x : ℤ, |x - y| ≤ (depthAt n t y : ℤ) → |h x - h' x| ≤ M) :
    |flowOf n b h r y - flowOf n b h' r y| ≤ M := by
  have h1 := flow_le_of_near (b := b) hn hd h h' hrt y hM
  have h2 := flow_le_of_near (b := b) hn hd h' h hrt y
    (fun x hx => by rw [abs_sub_comm]; exact hM x hx)
  rw [abs_le]; constructor <;> linarith

end TetrominoDeposition.Speed
