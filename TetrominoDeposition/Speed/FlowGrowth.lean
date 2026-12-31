/-
Le Chen. How far the real flow can move one site in time r ≤ t: at most the cell search extent
D at that site over (0,t] plus twice the gradient mass within distance D. This bounds the two
outside bonds in the window estimate. Book, Chapter 14. (M4d).
-/
module

public import TetrominoDeposition.Speed.WindowPath
public import TetrominoDeposition.Cell.Tilt
public import TetrominoDeposition.Cell.Stay
public import TetrominoDeposition.Cell.RouteSize
public import TetrominoDeposition.Cell.Extent

@[expose] public section
noncomputable section

open Set Function
open scoped NNReal

namespace TetrominoDeposition.Speed

open Graphical Cell

variable {n : Counts} {b : Bits}

/-- The cell search extent at site y over (0,t]. -/
def depthAt (n : Counts) (t : Time) (y : ℤ) : ℕ :=
  extent (seek .output n {0} {-1,0,1} 0 t y)

/-- Gradient mass on the 2D bonds starting at y − D. -/
def gradMass (h : Profile ℝ) (y : ℤ) (D : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (2*D), |h (y - D + j + 1) - h (y - D + j)|

lemma gradMass_nonneg (h : Profile ℝ) (y : ℤ) (D : ℕ) : 0 ≤ gradMass h y D :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

lemma telescope (h : Profile ℝ) (a : ℤ) :
    ∀ k : ℕ, |h (a + k) - h a| ≤ ∑ j ∈ Finset.range k, |h (a + j + 1) - h (a + j)| := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have e : h (a + ↑(k+1)) - h a = (h (a + k + 1) - h (a + k)) + (h (a + k) - h a) := by
      push_cast; ring_nf
    rw [e]
    exact (abs_add_le _ _).trans (by linarith)

lemma near_le_mass (h : Profile ℝ) {x y : ℤ} {D : ℕ} (hx : |x - y| ≤ D) :
    |h x - h (y - D)| ≤ gradMass h y D := by
  have hk : 0 ≤ x - (y - D) := by rw [abs_le] at hx; linarith
  obtain ⟨k, hk'⟩ := Int.eq_ofNat_of_zero_le hk
  have hkD : k ≤ 2*D := by rw [abs_le] at hx; omega
  have hx' : x = (y - D) + k := by omega
  rw [hx']
  refine (telescope h (y - D) k).trans ?_
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hkD)
    fun _ _ _ => abs_nonneg _

lemma near_diff (h : Profile ℝ) {x y : ℤ} {D : ℕ} (hx : |x - y| ≤ D) :
    |h x - h y| ≤ 2 * gradMass h y D := by
  have h1 := near_le_mass h hx
  have h2 := near_le_mass h (x := y) (y := y) (D := D) (by simp)
  calc |h x - h y| = |(h x - h (y - D)) - (h y - h (y - D))| := by ring_nf
    _ ≤ |h x - h (y - D)| + |h y - h (y - D)| := abs_sub _ _
    _ ≤ 2 * gradMass h y D := by linarith

/-- The flow never goes below the start. -/
lemma flow_ge (hn : good n) (h : Profile ℝ) (r : Time) (y : ℤ) : h y ≤ flowOf n b h r y := by
  have hs := passage_stay (b := marks b) (y := y) hn (zero_le : (0:Time) ≤ r)
  obtain ⟨q, hq⟩ : ∃ q : ℤ, passage n (marks b) 0 r y y = ↑q := by
    cases hp : passage n (marks b) 0 r y y with
    | bot => rw [hp] at hs; exact absurd hs (by simp)
    | coe q => exact ⟨q, rfl⟩
  have hq0 : (0 : ℤ) ≤ q := by rw [hq] at hs; exact_mod_cast hs
  have := score_le (b := marks b) hn (zero_le : (0:Time) ≤ r) h hq
  have : (0 : ℝ) ≤ q := by exact_mod_cast hq0
  linarith

/-- The flow moves a site by at most twice the near gradient mass plus the depth. -/
theorem flow_growth (hn : good n) (hd : exactDepth n) (h : Profile ℝ) {r t : Time}
    (hrt : r ≤ t) (y : ℤ) :
    |flowOf n b h r y - h y| ≤ 2 * gradMass h y (depthAt n t y) + depthAt n t y := by
  obtain ⟨x, q, hp, hf⟩ := winner (b := marks b) hn (zero_le : (0:Time) ≤ r) h y
  obtain ⟨cs, hroute⟩ := ((passage_coe hn (zero_le : (0:Time) ≤ r)).mp hp).1
  obtain ⟨hs, hxy, hq0, hql⟩ := ((route_bounds _ _ _ _ _ _ _ _ hroute).2.2 .output).2 b rfl
  have hseek : seek .output n {0} {-1,0,1} 0 t y cs.length :=
    series_mono hs (Ioc_subset_Ioc_right hrt)
  have hlen : cs.length ≤ depthAt n t y :=
    (hd .output {0} {-1,0,1} 0 t (zero_le : (0:Time) ≤ t) y cs.length).mp hseek
  have hlenR : (cs.length : ℝ) ≤ depthAt n t y := by exact_mod_cast hlen
  have hxD : |x - y| ≤ (depthAt n t y : ℤ) := hxy.trans (by exact_mod_cast hlen)
  have hnear := near_diff h hxD
  have hqR : (q : ℝ) ≤ cs.length := by exact_mod_cast hql
  have hge := flow_ge (b := b) hn h r y
  change |flow realStep n (marks b) 0 h r y - h y| ≤ _
  rw [abs_of_nonneg (by simpa using hge), hf]
  have := (abs_le.mp hnear).2
  linarith

/-- One bond of two flows stays within the start bond plus four growth terms. -/
theorem bond_growth (hn : good n) (hd : exactDepth n) (h h' : Profile ℝ) {r t : Time}
    (hrt : r ≤ t) (i : ℤ) :
    bondDiff (flowOf n b h r) (flowOf n b h' r) i ≤ bondDiff h h' i +
      (2 * gradMass h (i+1) (depthAt n t (i+1)) + depthAt n t (i+1)) +
      (2 * gradMass h i (depthAt n t i) + depthAt n t i) +
      (2 * gradMass h' (i+1) (depthAt n t (i+1)) + depthAt n t (i+1)) +
      (2 * gradMass h' i (depthAt n t i) + depthAt n t i) := by
  have a1 := flow_growth (b := b) hn hd h hrt (i+1)
  have a2 := flow_growth (b := b) hn hd h hrt i
  have a3 := flow_growth (b := b) hn hd h' hrt (i+1)
  have a4 := flow_growth (b := b) hn hd h' hrt i
  unfold bondDiff
  set F := flowOf n b h r
  set G := flowOf n b h' r
  have e : (F (i+1) - G (i+1)) - (F i - G i) =
      ((h (i+1) - h' (i+1)) - (h i - h' i)) + (F (i+1) - h (i+1)) - (F i - h i)
        - (G (i+1) - h' (i+1)) + (G i - h' i) := by ring
  rw [e]
  have t1 := abs_add_le (((h (i+1) - h' (i+1)) - (h i - h' i)) + (F (i+1) - h (i+1)) - (F i - h i)
        - (G (i+1) - h' (i+1))) (G i - h' i)
  have t2 := abs_sub (((h (i+1) - h' (i+1)) - (h i - h' i)) + (F (i+1) - h (i+1)) - (F i - h i))
    (G (i+1) - h' (i+1))
  have t3 := abs_sub (((h (i+1) - h' (i+1)) - (h i - h' i)) + (F (i+1) - h (i+1))) (F i - h i)
  have t4 := abs_add_le ((h (i+1) - h' (i+1)) - (h i - h' i)) (F (i+1) - h (i+1))
  linarith

end TetrominoDeposition.Speed
