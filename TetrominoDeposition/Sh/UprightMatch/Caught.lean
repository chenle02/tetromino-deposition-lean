/-
Le Chen. T:sh-order, I14b, I14c. The bar form of Exchange/MatchCaught.
-/
module

public import TetrominoDeposition.Sh.UprightMatch.Defs
public import TetrominoDeposition.Sh.UprightMatch.All
public import TetrominoDeposition.Sh.UprightMatch.Found

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Set

namespace TetrominoDeposition.Sh.Upright.MatchPort

open Exchange Exchange.Match

open Cell (AxisZ Tag)
open Shells Shells.Variables Shells.Lines

/-- Any portion in a strip that starts with an added launch costs at least -(σ+D+e) B. -/
theorem portion_low {Y : AxisZ} {o : ZeroOption} {p : History} {Q N : Set (ℝ × Tag)}
    (hY : Cutting Y) (hp : p.Valid Y o) {S : Scales} {v a r d e σ H D δ : ℝ} {k : ℕ}
    {l : Fin k → Datum} (hs : Single S v a r d e σ H l N Y) (hA : Allowed D δ d l) (hr : 0 < r)
    (hd : 0 < d) (hB : 0 ≤ S.B r) (hH : 0 ≤ H) (hD : 0 ≤ D) (he : 0 ≤ e)
    (hQ : ∀ q ∈ Q, Launch Y q.1 q.2) {t₀ t₁ : ℝ} (hN : ∀ q ∈ Q, q.1 = t₀ → q ∈ N)
    (h0 : p.On o (before t₀)) (h1 : p.On o (after t₁)) (h01 : t₀ ≤ t₁) (hu : Used Q p t₀)
    (ha : a ≤ t₀) (hb : t₁ ≤ a+d*r) (hz : t₁ < 0 ∨ 0 < t₀) :
    (-(D+e) - σ)*S.B r ≤ (cost v (p.restrict (before t₀) (after t₁))) := by
  rcases le_total ((cost v (p.restrict (before t₀) (after t₁)))) ((H-σ)*S.B r) with hc | hc
  · obtain ⟨-,-,i,h,-⟩ := strip_use hY hp hs hA hr hd hB (by linarith) hQ hN h0 h1 h01 hu ha hb
      hz hc
    have := (abs_le.mp (hA.1 i).2.2.2).1
    exact (mul_le_mul_of_nonneg_right (by linarith) hB).trans h
  · exact (mul_le_mul_of_nonneg_right (by linarith) hB).trans hc

/-- The four strips with one or two allowed lines each, as X09 gives them. -/
structure Drawn (S : Scales) (v r e H D δ : ℝ) (σ : Fin 4 → ℝ) (N : Fin 4 → Set (ℝ × Tag))
    (Y : AxisZ) (l : ∀ i, Fin (stripLines i) → Datum) : Prop where
  allowed : ∀ i, Allowed D δ (stripSpan i) (l i)
  single : ∀ i, Single S v (stripStart r i) r (stripSpan i) e (σ i) H (l i) (N i) Y

lemma span_pos (i : Fin 4) : 0 < stripSpan i := by
  fin_cases i <;> norm_num [stripSpan]

/-- Each strip lies on one side of the cut. -/
lemma strips_side {r : ℝ} (hr : 0 < r) (i : Fin 4) {t₀ t₁ : ℝ} (h0 : t₀ ∈ strips r i)
    (h1 : t₁ ∈ strips r i) : t₁ < 0 ∨ 0 < t₀ := by
  have a := h1.2
  have b := h0.1
  fin_cases i <;> simp [stripStart,stripSpan] at a b
  · exact .inl (by linarith)
  · exact .inl (by linarith)
  · exact .inr (by linarith)
  · exact .inr (by linarith)

/-- hs' of `uses_all`, from the four strips. -/
theorem Drawn.low {Y : AxisZ} {o : ZeroOption} {p : History} {Q : Set (ℝ × Tag)} {S : Scales}
    {v r e H D δ : ℝ} {σ : Fin 4 → ℝ} {N : Fin 4 → Set (ℝ × Tag)}
    {l : ∀ i, Fin (stripLines i) → Datum} (h : Drawn S v r e H D δ σ N Y l) (hY : Cutting Y)
    (hp : p.Valid Y o) (hr : 0 < r) (hB : 0 ≤ S.B r) (hH : 0 ≤ H) (hD : 0 ≤ D) (he : 0 ≤ e)
    (hQ : ∀ q ∈ Q, Launch Y q.1 q.2) (hN : ∀ i, ∀ q ∈ Q, q.1 ∈ strips r i → q ∈ N i) :
    ∀ i, ∀ t₀ ∈ strips r i, ∀ t₁ ∈ strips r i, t₀ ≤ t₁ → p.On o (before t₀) →
      p.On o (after t₁) → Used Q p t₀ →
      (-(D+e) - σ i)*S.B r ≤ (cost v (p.restrict (before t₀) (after t₁))) :=
  fun i _ h0 _ h1 h01 o0 o1 hu => portion_low hY hp (h.single i) (h.allowed i) hr (span_pos i) hB
    hH hD he hQ (fun q hq e => hN i q hq (e ▸ h0)) o0 o1 h01 hu h0.1.le h1.2.le
    (strips_side hr i h0 h1)

/-- A path of the changed clocks with the saving of all four strips, up to one unit, has a
portion in each strip, and each portion costs at most (H-σ) B. -/
theorem caught {s : System} {X Y : AxisZ} {o : ZeroOption} {p q : History} {J J' : Bool}
    {g c' : ℝ} {Q M : Set (ℝ × Tag)} (hY : Cutting Y)
    (hp : p.Across Y o (before (-s.cut.1)) (before s.rest)) (ho : Offered s J p.start g)
    (hQf : Q.Finite) (h : ∀ t z, Launch Y t z ↔ Launch X t z ∨ (t,z) ∈ Q) (hM : M.Finite)
    (hQM : Q ⊆ M) (hk : ∀ t z, (t,z) ∉ M → (Launch Y t z ↔ Launch s.axis t z)) {S : Scales}
    {v r e H D δs : ℝ} {σ : Fin 4 → ℝ} {N : Fin 4 → Set (ℝ × Tag)}
    {l : ∀ i, Fin (stripLines i) → Datum} (hl : Drawn S v r e H D δs σ N Y l) (hr : 0 < r)
    (hB : 0 < S.B r) (hin : ∀ q ∈ Q, ∃ i, q.1 ∈ strips r i)
    (hN : ∀ i, ∀ q ∈ Q, q.1 ∈ strips r i → q ∈ N i) {K A L δ η τ x c : ℝ}
    (hbox : ∀ q ∈ M, |q.1| ≤ 2*r ∧ |(q.2.1:ℝ)| + 2 ≤ K*S.W r)
    (hT : Swaps.BoundedPaths X o v r (S.W r) (S.B r) 8 K A L δ η)
    (hT' : Swaps.BoundedPaths s.axis none v r (S.W r) (S.B r) 8 K A L δ η)
    (hC : Swaps.Connections s.axis o v r (S.W r) (S.B r) 8 K (1/16) L δ η)
    (hbest : ∀ J p c, s.Runs o J p c → c + (pay p) ≤ (Windows.best s J) + τ*S.B r)
    (hq : s.Runs none J' q c') (hx : (Windows.best s J') - x*S.B r ≤ c' + (pay q))
    (q1 : q.On none (before (-(3*r)))) (q2 : q.On none (before (3*r)))
    (n1 : |(q.site (before (-(3*r))):ℝ)| ≤ K*S.W r) (n2 : |(q.site (before (3*r)):ℝ)| ≤ K*S.W r)
    (hL : 0 ≤ L) (hτ : 0 ≤ τ) (hx0 : 0 ≤ x) (hcc : 3*L+τ+x ≤ c) (hD : 0 ≤ D) (he : 0 ≤ e)
    (hσ : ∀ i, 10*H ≤ σ i) (hV : (cost v p) - g ≤ classCost s v J - (∑ i, σ i - 1)*S.B r)
    (hH : 1+6*c+4*(D+e) < H) :
    ∃ t₀ t₁ : Fin 4 → ℝ, Portion Q o p (strips r) t₀ t₁ ∧
      (∀ i, Used Q p (t₀ i) ∧ Used Q p (t₁ i)) ∧
      ∀ i, (cost v (p.restrict (before (t₀ i)) (after (t₁ i)))) ≤ (H - σ i)*S.B r := by
  obtain ⟨t₀,t₁,k⟩ := uses_all (CuttingPlanarity.cutting s.axis) hY hp ho hQf h hM hQM hk
    (strips_lt hr) hr hB hin hbox hT hT' hC (by norm_num) hbest hq hx q1 q2 n1 n2 hL hτ hx0 hcc
    (by linarith : 0 ≤ D+e) hσ (hl.low hY hp.1 hr hB.le (by linarith) hD he
      (fun q hq => (h _ _).mpr (.inr hq)) hN) hV hH
  exact ⟨t₀,t₁,⟨fun i => (k i).1,fun i => (k i).2.1,fun i => (k i).2.2.1,
    fun i => (k i).2.2.2.1,fun i => (k i).2.2.2.2.1,fun i => (k i).2.2.2.2.2.2.2.1⟩,
    fun i => ⟨(k i).2.2.2.2.2.1,(k i).2.2.2.2.2.2.1⟩,fun i => (k i).2.2.2.2.2.2.2.2⟩

end TetrominoDeposition.Sh.Upright.MatchPort
