/-
Le Chen. L:tt-return. Book, Chapter 16. The free end of the shortfall makes the way back
to the starting site unnecessary, so one pair of bins is used here and no second interval.
-/
module

public import TetrominoDeposition.Shells.GainTarget
public import TetrominoDeposition.Shells.GainBins
public import TetrominoDeposition.Shells.GainBox

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter

namespace TetrominoDeposition.Shells.GainReturn

open Cell (AxisZ)
open Diameter (panel ClockLaw)
open Variables (Scales)
open Free (bin)
open GainLinks GainLaw GainPeak GainBins Interior

variable {S : Scales} {s v a ρ : ℝ} {X : AxisZ} {p : History}

lemma full_cost (cut : Cutting X) (hp : p.Valid X none) (v : ℝ) :
    (p.restrict p.first p.last).cost v = p.cost v := by
  have h := Variables.cost_split cut hp (a := p.last) ⟨hp.2.1,hp.2.2.1,le_rfl⟩ v
  rw [ForceEvent.restrict_self] at h
  linarith

lemma peak_cost (cut : Cutting X) (hp : p.Valid X none) {r : ℝ} (h : PeakAtMost v r p) :
    p.cost v ≤ r := by
  rw [← full_cost cut hp v]
  exact h.2 _ _ ⟨hp.1,le_rfl,hp.2.2.1⟩ ⟨hp.2.1,hp.2.2.1,le_rfl⟩ hp.2.2.1

/-- A path of small cost without a large gain has many pieces without a large cost. -/
lemma pieces (cut : Cutting X) (hs : 0 < s) (hρ : 0 < ρ) {N : ℕ} {y : ℤ}
    (hp : panel a (N*s) X p) (hy : p.start = y)
    (low : ∀ c d, p.On none c → p.On none d → c ≤ d → -ρ ≤ (p.restrict c d).cost v)
    (h1 : p.cost v ≤ N*ρ) (h2 : p.cost v ≤ N*S.B s) :
    Good S v a s (10*ρ) y N X := by
  classical
  let c : ℕ → Layer := fun j => before (a+j*s)
  have mono : ∀ {i j : ℕ}, i ≤ j → c i ≤ c j := by
    intro i j h
    have : (i:ℝ)*s ≤ j*s := mul_le_mul_of_nonneg_right (by exact_mod_cast h) hs.le
    exact Prod.Lex.toLex_mono (Prod.mk_le_mk.mpr ⟨by linarith,le_rfl⟩)
  have c0 : c 0 = p.first := by rw [hp.2.1]; simp [c]
  have cN : c N = p.last := hp.2.2.symm
  have on : ∀ j ≤ N, p.On none (c j) := fun j hj =>
    ⟨.inl rfl,c0 ▸ mono (Nat.zero_le j),cN ▸ mono hj⟩
  let q : ℕ → History := fun j => p.restrict (c j) (c (j+1))
  have ends : ∀ j < N, Endpoints X none (c j) (c (j+1)) (p.site (c j)) (p.site (c (j+1))) (q j) :=
    fun j hj => Variables.cut_endpoints cut hp.1 (on j hj.le) (on (j+1) hj) (mono (Nat.le_succ j))
  have sum : ∀ n ≤ N, ∑ j ∈ Finset.range n, (q j).cost v = (p.restrict (c 0) (c n)).cost v := by
    intro n hn
    induction n with
    | zero => rw [ForceEvent.restrict_self]; simp
    | succ n ih =>
      rw [Finset.sum_range_succ,ih (Nat.le_of_succ_le hn),
        Variables.cut_cost cut hp.1 (on 0 (Nat.zero_le _)) (on n (Nat.le_of_succ_le hn))
          (on (n+1) hn) (mono (Nat.zero_le n)) (mono (Nat.le_succ n)) v]
  have hsum : ∑ j ∈ Finset.range N, (q j).cost v = p.cost v := by
    rw [sum N le_rfl,c0,cN,full_cost cut hp.1]
  let G := (Finset.range N).filter fun j => (q j).cost v ≤ 8*ρ
  refine ⟨q,fun j => p.site (c j),?_,?_,hsum.trans_le h2,G,Finset.filter_subset _ _,?_,?_⟩
  · change p.site (c 0) = y
    rw [c0,← hy]
    exact (Diameter.splice_start cut hp.1).symm
  · intro j hj
    obtain ⟨e1,e2,e3⟩ := ends j hj
    refine ⟨?_,e2,e3⟩
    unfold panel
    rw [show a+j*s+s = a+(j+1:ℕ)*s by push_cast; ring]
    exact e1
  · have h3 : ∑ j ∈ Finset.range N, (if (q j).cost v ≤ 8*ρ then -ρ else 8*ρ) ≤
        ∑ j ∈ Finset.range N, (q j).cost v := by
      refine Finset.sum_le_sum fun j hj => ?_
      have hj' := Finset.mem_range.mp hj
      split
      · exact low _ _ (on j hj'.le) (on (j+1) hj') (mono (Nat.le_succ j))
      · rename_i h; exact (not_le.mp h).le
    rw [hsum] at h3
    have h4 : ∑ j ∈ Finset.range N, (if (q j).cost v ≤ 8*ρ then -ρ else 8*ρ) =
        N*(8*ρ) - G.card*(9*ρ) := by
      have : ∀ j ∈ Finset.range N, (if (q j).cost v ≤ 8*ρ then -ρ else 8*ρ) =
          8*ρ - (if (q j).cost v ≤ 8*ρ then 9*ρ else 0) := by
        intro j _; split <;> ring
      rw [Finset.sum_congr rfl this,Finset.sum_sub_distrib,← Finset.sum_filter]
      simp [G]
    rw [h4] at h3
    have h5 : ((N:ℝ)*7)*ρ ≤ ((G.card:ℝ)*9)*ρ := by linarith
    have h6 := le_of_mul_le_mul_right h5 hρ
    have : (0:ℝ) ≤ N := Nat.cast_nonneg N
    linarith
  · intro j hj
    obtain ⟨hj1,hj2⟩ := Finset.mem_filter.mp hj
    have hj' := Finset.mem_range.mp hj1
    refine ⟨by positivity,fun x z hx hz hxz => ?_⟩
    have o1 := on j hj'.le
    have o2 := on (j+1) hj'
    have ox : p.On none x := ⟨hx.1,o1.2.1.trans hx.2.1,hx.2.2.trans o2.2.2⟩
    have oz : p.On none z := ⟨hz.1,o1.2.1.trans hz.2.1,hz.2.2.trans o2.2.2⟩
    have hx1 : c j ≤ x := hx.2.1
    have hz1 : z ≤ c (j+1) := hz.2.2
    rw [Variables.cut_cut cut hp.1 o1 o2 hx1 hxz hz1]
    have e1 := Variables.cut_cost cut hp.1 o1 ox o2 hx1 (hxz.trans hz1) v
    have e2 := Variables.cut_cost cut hp.1 ox oz o2 hxz hz1 v
    have l1 := low _ _ o1 ox hx1
    have l2 := low _ _ oz o2 hz1
    change (p.restrict (c j) (c (j+1))).cost v ≤ 8*ρ at hj2
    linarith

end TetrominoDeposition.Shells.GainReturn
