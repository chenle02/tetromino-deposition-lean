/-
Le Chen. III.1, Chapter 20. Adapted from Ring/Join/Based.lean for the square word length.
-/
module

public import TetrominoDeposition.Sh.AnchorCrossings.Slabs.III1.Mesh

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal

namespace TetrominoDeposition.Sh.Crossing.Slab.III1
open Graphical Cell
open Ring.Join hiding join_cost linkOK top_chain_at bot_chain_at central_link_at RouteJoin ends_route route_of_good

/-- An interior square route: a route from x down to y
over (a', b'] with a ≤ a' ≤ b' < b, of cost ≤ K over the whole duration b − a. -/
def RouteJoin (n : Counts) (m : Bits) (v : ℝ) (a b : Time) (x y : ℤ) (K : ℝ) : Prop :=
  ∃ (a' b' : Time) (cs : List ℤ) (q : ℤ), a ≤ a' ∧ a' ≤ b' ∧ b' < b ∧
    Route n (marks m) a' x (Ioc a' b') cs y q ∧ v * ((b : ℝ) - a) - (cs.length : ℝ) ≤ K

lemma RouteJoin.mono {n : Counts} {m : Bits} {v : ℝ} {a b : Time} {x y : ℤ} {K K' : ℝ}
    (h : RouteJoin n m v a b x y K) (hK : K ≤ K') : RouteJoin n m v a b x y K' := by
  obtain ⟨a', b', cs, q, h1, h2, h3, hr, hq⟩ := h
  exact ⟨a', b', cs, q, h1, h2, h3, hr, hq.trans hK⟩

/-- `ends_joined` in route form: the two end walks (word length ≥ 0) and the middle route glue
into one route over (a', b'], of cost ≤ K + v((b − a) − (g₂ − g₁)). -/
lemma ends_route {n : Counts} {m : Bits} {v : ℝ} {a a' g₁ g₂ b' b : Time}
    {x xh yh y : ℤ} {K : ℝ}
    (h1 : a ≤ a') (h2 : a' ≤ g₁) (h3 : g₁ ≤ g₂) (h4 : g₂ ≤ b') (h5 : b' < b)
    (top : ∃ cs q, Route n (marks m) g₂ x (Ioc g₂ b') cs xh q ∧ 0 ≤ q)
    (mid : ∃ cs q, Route n (marks m) g₁ xh (Ioc g₁ g₂) cs yh q ∧ v * ((g₂ : ℝ) - g₁) - (cs.length : ℝ) ≤ K)
    (bot : ∃ cs q, Route n (marks m) a' yh (Ioc a' g₁) cs y q ∧ 0 ≤ q) :
    RouteJoin n m v a b x y (K + v * (((b : ℝ) - a) - ((g₂ : ℝ) - g₁))) := by
  have top' : ∃ cs d, Route n (marks m) g₂ x (Ioc g₂ b') cs xh d ∧
      v * ((b' : ℝ) - g₂) - (cs.length : ℝ) ≤ v * ((b' : ℝ) - g₂) := by
    obtain ⟨cs, q, hr, _⟩ := top
    exact ⟨cs, q, hr, sub_le_self _ (Nat.cast_nonneg _)⟩
  have bot' : ∃ cs e, Route n (marks m) a' yh (Ioc a' g₁) cs y e ∧
      v * ((g₁ : ℝ) - a') - (cs.length : ℝ) ≤ v * ((g₁ : ℝ) - a') := by
    obtain ⟨cs, q, hr, _⟩ := bot
    exact ⟨cs, q, hr, sub_le_self _ (Nat.cast_nonneg _)⟩
  have upper := join_cost h3 h4 top' mid
  obtain ⟨cs, q, hr, hq⟩ := join_cost h2 (h3.trans h4) upper bot'
  exact ⟨a', b', cs, q, h1, h2.trans (h3.trans h4), h5, hr, by linarith⟩

/-- J2 step 7 (e), the deterministic assembly. On the good event (every link of the chains
and the central link good, every end walk good) every admissible (s, r, x, y) is joined, at
the cost of the chains, the central link and the two end windows. -/
lemma route_of_good {B : ℝ → ℝ} {t₀ a b R : ℝ} (hR : Ratios B t₀ a b R)
    {o v D t z ts D' K k u C₂ : ℝ} {J : ℕ} {n : Counts} {m : Bits}
    (hD : 1 ≤ D) (hts : 0 < ts) (hC₂ : 16 * ts ≤ C₂) (hC₂t : 2 * t₀ ≤ C₂) (hu : 1 ≤ u)
    (ht : 0 < t) (hfit : ∀ j ≤ J, C₂ * (u + j) ≤ levelLen t j)
    (hD' : (2 * D + 1) * (8 / 3) + 2 / B t₀ ^ 2 ≤ D')
    (gT : ∀ j < J, ∀ τ ∈ topLinksAt o D t z (D * B t ^ 2) ts D' B u j,
      linkOK n (marks m) v K k (12 * (u + j)) B τ)
    (gB : ∀ j < J, ∀ τ ∈ botLinksAt o D t z (D * B t ^ 2) ts D' B u j,
      linkOK n (marks m) v K k (12 * (u + j)) B τ)
    (gC : ∀ τ ∈ centralLinksAt o D t z (D * B t ^ 2) ts D' B u, linkOK n (marks m) v K k u B τ)
    (wT : ∀ τ ∈ topWalksAt o D t z (D * B t ^ 2) B J, ∃ cs q,
      Route n (marks m) τ.1 τ.2.1 (Ioc τ.1 (τ.1 + walkLen t J)) cs τ.2.2 q ∧ 0 ≤ q)
    (wB : ∀ τ ∈ botWalksAt o D t z (D * B t ^ 2) B J, ∃ cs q,
      Route n (marks m) τ.1 τ.2.1 (Ioc τ.1 (τ.1 + walkLen t J)) cs τ.2.2 q ∧ 0 ≤ q)
    {s r : Time} {x y : ℤ} (ho : 0 ≤ o) (hos : o ≤ s) (hr : (r : ℝ) ≤ o + D * t) (h1 : t / 2 ≤ (r : ℝ) - s)
    (h2 : (r : ℝ) - s ≤ 2 * t) (hx : |(x : ℝ) - z| ≤ D * B t ^ 2)
    (hy : |(y : ℝ) - z| ≤ D * B t ^ 2) :
    RouteJoin n m v s r x y
      ((∑ i ∈ Finset.range J, K * B (((gridDown (levelLen t (i + 1)) r).toNNReal : ℝ) -
          (gridDown (levelLen t i) r).toNNReal) * (12 * (u + i)) ^ k) +
        (K * B (((gridDown (levelLen t 0) r).toNNReal : ℝ) - (gridUp (levelLen t 0) s).toNNReal) *
            u ^ k +
          ∑ i ∈ Finset.range J, K * B (((gridUp (levelLen t (J - (i + 1))) s).toNNReal : ℝ) -
            (gridUp (levelLen t (J - i)) s).toNNReal) * (12 * (u + (J - (i + 1) : ℕ))) ^ k) +
        v * (((r : ℝ) - s) - (((gridDown (levelLen t J) r).toNNReal : ℝ) -
          (gridUp (levelLen t J) s).toNNReal))) := by
  have ht₀ : 1 ≤ t₀ := hR.1
  have hs0 : (0 : ℝ) ≤ s := s.coe_nonneg
  have hD3 : 8 / 3 + 2 / B t₀ ^ 2 ≤ D' := by
    have : (8 : ℝ) / 3 ≤ (2 * D + 1) * (8 / 3) := by nlinarith
    linarith
  have hρ : |(x : ℝ) - z| ≤ D * B t ^ 2 := hx
  have hlen : ∀ i, levelLen t i ≤ t / 32 := fun i => by
    unfold levelLen; exact div_le_self (by positivity) (one_le_pow₀ (by norm_num))
  set hJ := levelLen t J with hJ_def
  have hhJ : 0 < hJ := levelLen_pos ht J
  have h0fit : C₂ * u ≤ levelLen t 0 := by simpa using hfit 0 (Nat.zero_le _)
  -- the chains and the central link
  have top := top_chain_at hR hts hC₂ hC₂t hu ht hfit hD3 gT (r := r) (x := x) ho (by linarith) hr hρ
  have bot := bot_chain_at hR hts hC₂ hC₂t hu ht hfit hD3 gB (s := s) (y := y) hos (by linarith) hy
  have cen := central_link_at hR hD hts hC₂ hC₂t hu ht h0fit hD' gC hos hr h1 h2 hx hy
  -- the times, as reals
  have hgap := central_gap ht hs0 h1 h2
  have hupJ := gridUp_bounds hhJ hs0
  have hdnJ := gridDown_bounds (b := (r : ℝ)) hhJ
  have hup0 := up_le ht hs0 J
  have hdn0 := down_le (b := (r : ℝ)) ht J
  have hend := end_times (b := (r : ℝ)) hhJ hs0
  rw [← hJ_def] at hup0 hdn0
  have c1 : ((gridUp hJ s).toNNReal : ℝ) = gridUp hJ s := Real.coe_toNNReal _ (by linarith)
  have c2 : ((gridUp (levelLen t 0) s).toNNReal : ℝ) = gridUp (levelLen t 0) s :=
    Real.coe_toNNReal _ (by linarith)
  have c3 : ((gridDown (levelLen t 0) r).toNNReal : ℝ) = gridDown (levelLen t 0) r :=
    Real.coe_toNNReal _ (by linarith)
  have c4 : ((gridDown hJ r).toNNReal : ℝ) = gridDown hJ r := Real.coe_toNNReal _ (by linarith)
  have cw : (walkLen t J : ℝ) = hJ / 2 := Real.coe_toNNReal _ (by linarith)
  have ca : ((gridUp hJ s - hJ / 2).toNNReal : ℝ) = gridUp hJ s - hJ / 2 :=
    Real.coe_toNNReal _ (by linarith)
  have o1 : (gridUp hJ s).toNNReal ≤ (gridUp (levelLen t 0) s).toNNReal :=
    Real.toNNReal_le_toNNReal hup0
  have o2 : (gridUp (levelLen t 0) s).toNNReal ≤ (gridDown (levelLen t 0) r).toNNReal :=
    Real.toNNReal_le_toNNReal (by linarith)
  have o3 : (gridDown (levelLen t 0) r).toNNReal ≤ (gridDown hJ r).toNNReal :=
    Real.toNNReal_le_toNNReal hdn0
  -- the middle part
  have mid := join_cost (o1.trans o2) o3 top (join_cost o1 o2 cen bot)
  -- the end walks
  obtain ⟨hm0, -⟩ := mesh_bounds B t J
  obtain ⟨idT, eqT⟩ := down_index_at (o := o) (D := D) (t := t) hhJ (by linarith [hlen J]) hr
  obtain ⟨idB, eqB⟩ := up_index_at (o := o) (D := D) (t := t) hhJ hs0 hos (by linarith)
  have memT : ((gridDown hJ r).toNNReal, x, gridSite (mesh B t J) x) ∈
      topWalksAt o D t z (D * B t ^ 2) B J := by
    simp only [topWalksAt, Finset.mem_image]
    exact ⟨(⌈(r : ℝ) / hJ⌉ - 2, x), Finset.mem_product.mpr ⟨idT, endSites_mem hx⟩,
      by rw [eqT, hJ_def]⟩
  have memB : ((gridUp hJ s - hJ / 2).toNNReal, gridSite (mesh B t J) y, y) ∈
      botWalksAt o D t z (D * B t ^ 2) B J := by
    simp only [botWalksAt, Finset.mem_image]
    exact ⟨(((⌊(s : ℝ) / hJ⌋₊ + 2 : ℕ) : ℤ), y), Finset.mem_product.mpr ⟨idB, endSites_mem hy⟩,
      by rw [eqB, hJ_def]⟩
  have topW := wT _ memT
  have botW := wB _ memB
  have hsum : (gridUp hJ s - hJ / 2).toNNReal + walkLen t J = (gridUp hJ s).toNNReal := by
    apply NNReal.coe_injective
    rw [NNReal.coe_add, ca, cw, c1]; ring
  rw [hsum] at botW
  have j := ends_route (m := m) (v := v)
    (a := s) (a' := (gridUp hJ s - hJ / 2).toNNReal) (b' := (gridDown hJ r).toNNReal + walkLen t J)
    (b := r)
    (NNReal.coe_le_coe.mp (by rw [ca]; linarith)) (Real.toNNReal_le_toNNReal (by linarith))
    ((o1.trans o2).trans o3) le_self_add
    (NNReal.coe_lt_coe.mp (by rw [NNReal.coe_add, c4, cw]; linarith)) topW mid botW
  convert j using 2

end TetrominoDeposition.Sh.Crossing.Slab.III1
