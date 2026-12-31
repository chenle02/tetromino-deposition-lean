/-
Le Chen. T:sh-order, I11a. P:sh-bar-count A1. Book, Chapter 20. Short pieces, including
duration zero. Adapted to the bar reward from Shells.Intervals.Pieces.
-/
module

public import TetrominoDeposition.Sh.UprightOrdinaryProofSplice
public import TetrominoDeposition.Shells.Intervals.Errors
public import TetrominoDeposition.Shells.Variables.Instant

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped NNReal

namespace TetrominoDeposition.Sh.Upright.Ordinary

open Shells Shells.Variables

open Cell (AxisZ)
open Interior (allowance)
open Shells.Intervals (size size_one allowance_le budget log_nonneg)

/-- The slab comparison restricted to the chosen smaller cone.
The first field bounds the possible loss across two faces at the same time. -/
structure Estimate (S : Scales) (v : ℝ) (F : Shape) (ε C : ℝ) (k : ℕ)
    (a T y u : ℝ) (X : AxisZ) : Prop where
  instant : ∀ p : History, p.Valid X none → a ≤ time p.first → time p.last ≤ a+T →
    time p.first = time p.last → |cost v p| ≤ 2
  positive : ∀ c d, IsLayer none c → IsLayer none d →
    a ≤ time c → time d ≤ a+T → time c < time d →
    ∀ i j : ℤ,
      let h := time d - time c
      let z := (j:ℝ) - i
      let A := allowance S T y u h i j
      (∀ p, Endpoints X none c d i j p →
        (1-ε) * F.Φ h z - C * S.errB h * A^k ≤ cost v p) ∧
      (|z| ≤ F.q * h → C * A^k ≤ h → ∃ p, Endpoints X none c d i j p ∧
        cost v p ≤ (1+ε) * F.Φ h z + C * S.errB h * A^k)

/-- Near minimization at fixed start, either free or between two fixed sites. -/
def Tested (X : AxisZ) (c d : Layer) (v r e : ℝ) (p : History) : Prop :=
  p.Across X none c d ∧
    ((∀ q : History, q.Across X none c d → q.start = p.start → cost v p ≤ cost v q + e) ∨
      (|(p.finish : ℝ) - p.start| ≤ r ∧
        ∀ q, Endpoints X none c d p.start p.finish q → cost v p ≤ cost v q + e))

/-- E:tt-piece at every scale l ≥ s, for ordinary paths in the slab with one
end within M of y. The error e is relative to b(l). Duration zero is included. -/
def Lower (S : Scales) (F : Shape) (v ε e a T s y M : ℝ) (X : AxisZ) : Prop :=
  ∀ (l : ℝ) (p : History), s ≤ l → l ≤ T → p.Valid X none →
    a ≤ time p.first → time p.last ≤ a+T → p.duration ≤ l →
    (|(p.start:ℝ)-y| ≤ M ∨ |(p.finish:ℝ)-y| ≤ M) →
    (1-ε) * F.Φ p.duration ((p.finish:ℝ)-p.start) - e * S.B l ≤ Upright.cost v p

/-- E:tt-parent, for whole intervals of length at least s inside the cone. -/
def Upper (S : Scales) (F : Shape) (v ε e a T s y M : ℝ) (X : AxisZ) : Prop :=
  ∀ c d, IsLayer none c → IsLayer none d → a ≤ time c → time d ≤ a+T →
    let l := time d - time c
    s ≤ l → ∀ i j : ℤ, |(i:ℝ)-y| ≤ M → |(j:ℝ)-i| ≤ F.q*l →
      ∃ p, Endpoints X none c d i j p ∧
        Upright.cost v p ≤ (1+ε) * F.Φ l ((j:ℝ)-i) + e * S.B l

variable {S : Scales} {F : Shape} {v : ℝ → ℝ} {B₀ : ℝ}

lemma time_mono_of {X : AxisZ} {p : History} (hp : p.Valid X none) :
    time p.first ≤ time p.last := Variables.time_mono hp.2.2.1

/-- One event of P:tt-cost gives both bounds in every window of radius
(D+V L^k) W_T, with an error of order b(l) L^k, under the size test. -/
lemma pieces (f : S.Physical v) (g : F.Valid S v B₀) {ε C V : ℝ} (hε : 0 ≤ ε) (hC : 1 ≤ C)
    (hV : 0 ≤ V) (k : ℕ) :
    ∃ E : ℝ, 1 ≤ E ∧ ∀ (a T D u s : ℝ) (y : ℝ) (X : AxisZ), 1 ≤ u → 0 ≤ D → S.t₀ ≤ s → s ≤ T →
      let L := size T D u s
      E * L^k ≤ s → Estimate S (v 0) F ε C k a T y u X →
      Lower S F (v 0) ε (E*L^k) a T s y ((D + V*L^k) * S.W T) X ∧
      Upper S F (v 0) ε (E*L^k) a T s y ((D + V*L^k) * S.W T) X := by
  obtain ⟨E₀, hE₀, hb⟩ := budget f k
  let Q := 1 + Real.log (1+V) + k
  have hQ : 1 ≤ Q := by
    have := Real.log_nonneg (show 1 ≤ 1+V by linarith)
    have : (0:ℝ) ≤ k := k.cast_nonneg
    simp only [Q]; linarith
  have ht0 := f.t₀_pos
  have hbt := f.pos _ ht0
  have hsl := g.slope_pos
  have hP : 0 < C*Q^k := by positivity
  let R := C*Q^k*E₀
  let R' := C*Q^k*3^k
  let R'' := (2*F.slope+2)/S.B S.t₀
  have hR : 1 ≤ R := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le hC (one_le_pow₀ hQ)) hE₀
  have hR' : 0 ≤ R' := by positivity
  have hR'' : 0 ≤ R'' := by positivity
  refine ⟨R+R'+R'', by linarith, ?_⟩
  intro a T D u s y X hu hD hs hsT L size cost
  have hs0 := ht0.trans_le hs
  have hL : 1 ≤ L := size_one hu (hs0.le.trans hsT) hs0 hD
  have hLk : 1 ≤ L^k := one_le_pow₀ hL
  have err (l d : ℝ) (i j : ℤ) (h1 : s ≤ l) (h2 : l ≤ T) (h3 : d ≤ l)
      (near : min |(i:ℝ)-y| |(j:ℝ)-y| ≤ (D + V*L^k) * S.W T) :
      C * S.errB d * allowance S T y u d i j ^ k ≤ R * L^k * S.B l ∧
      C * allowance S T y u d i j ^ k ≤ C * (Q * L * (1 + Real.log (2 + l / max 1 d)))^k := by
    obtain ⟨ha, hA⟩ := allowance_le f (d := d) hu hs h1 h2 hD hV near
    have hp := pow_le_pow_left₀ ha hA k
    refine ⟨?_, mul_le_mul_of_nonneg_left hp (by linarith)⟩
    have he := f.errB_pos d
    calc _ ≤ C * S.errB d * (Q * L * (1 + Real.log (2 + l / max 1 d)))^k :=
          mul_le_mul_of_nonneg_left hp (by positivity)
      _ = C*Q^k*L^k * (S.errB d * (1 + Real.log (2 + l / max 1 d))^k) := by
          rw [mul_pow, mul_pow]; ring
      _ ≤ C*Q^k*L^k * (E₀ * S.B l) :=
          mul_le_mul_of_nonneg_left (hb d l (hs.trans h1) h3) (by positivity)
      _ = _ := by simp only [R]; ring
  have scale {l : ℝ} (h1 : s ≤ l) : 0 < S.B l ∧ S.B S.t₀ ≤ S.B l :=
    ⟨f.pos l (hs0.trans_le h1), f.mono (mem_Ioi.mpr ht0) (mem_Ioi.mpr (hs0.trans_le h1)) (hs.trans h1)⟩
  have total {l : ℝ} (h1 : s ≤ l) : R * L^k * S.B l ≤ (R+R'+R'') * L^k * S.B l := by
    have := (scale h1).1
    gcongr
    linarith
  constructor
  · intro l p h1 h2 hp ha hb' hd near
    rcases (time_mono_of hp).eq_or_lt with he | hlt
    · have hm := (Variables.instant hp he (v 0)).1
      have hc := cost.instant p hp ha hb' he
      rw [History.duration, he, sub_self, g.at_zero]
      have h3 : 2*F.slope+2 ≤ (R+R'+R'') * L^k * S.B l := by
        have h4 : R'' * S.B S.t₀ = 2*F.slope+2 := div_mul_cancel₀ _ hbt.ne'
        have h5 : R'' * S.B S.t₀ ≤ (R+R'+R'') * L^k * S.B l := by
          refine mul_le_mul ?_ (scale h1).2 hbt.le (by positivity)
          exact (show R'' ≤ R+R'+R'' by linarith).trans (le_mul_of_one_le_right (by linarith) hLk)
        linarith
      linarith [mul_le_mul_of_nonneg_left hm hsl.le, (abs_le.mp hc).1,
        mul_nonneg hε (mul_nonneg hsl.le (abs_nonneg ((p.finish:ℝ)-p.start)))]
    · have h := (cost.positive p.first p.last hp.1 hp.2.1 ha hb' hlt p.start p.finish).1 p
        ⟨⟨hp, rfl, rfl⟩, rfl, rfl⟩
      have h3 := (err l p.duration p.start p.finish h1 h2 hd (min_le_iff.mpr near)).1
      exact (sub_le_sub_left (h3.trans (total h1)) _).trans h
  · intro c d hc hd ha hb' l h1 i j near hz
    have hl0 := hs0.trans_le h1
    have h2 : l ≤ T := by simp only [l]; linarith
    obtain ⟨h3, h4⟩ := err l l i j h1 h2 le_rfl (min_le_iff.mpr (.inl near))
    have h5 : 1 + Real.log (2 + l / max 1 l) ≤ 3 := by
      have hm : 0 < max 1 l := lt_max_of_lt_left one_pos
      have : l / max 1 l ≤ 1 := (div_le_one hm).mpr (le_max_right _ _)
      have h6 : 0 ≤ l / max 1 l := by positivity
      linarith [Real.log_le_sub_one_of_pos (show 0 < 2 + l / max 1 l by linarith)]
    have h6 : 0 ≤ 1 + Real.log (2 + l / max 1 l) := by
      linarith [log_nonneg (show 0 ≤ l / max 1 l by positivity)]
    have h7 : C * allowance S T y u l i j ^ k ≤ l := by
      refine h4.trans (le_trans ?_ (size.trans h1))
      calc C * (Q * L * (1 + Real.log (2 + l / max 1 l)))^k ≤ C * (Q*L*3)^k := by gcongr
        _ = R' * L^k := by simp only [R']; rw [mul_pow, mul_pow]; ring
        _ ≤ _ := by gcongr; linarith
    obtain ⟨p, hp, hcost⟩ := (cost.positive c d hc hd ha hb' (sub_pos.mp hl0) i j).2 hz h7
    exact ⟨p, hp, hcost.trans (add_le_add_right (h3.trans (total h1)) _)⟩

end TetrominoDeposition.Sh.Upright.Ordinary
