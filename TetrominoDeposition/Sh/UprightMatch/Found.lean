/-
Le Chen. T:sh-order, I14b, I14c. The bar form of Exchange/MatchFound.
-/
module

public import TetrominoDeposition.Sh.UprightMatch.Defs
public import TetrominoDeposition.Sh.UprightMatch.Assembled
public import TetrominoDeposition.Sh.UprightMatch.Gaps
public import TetrominoDeposition.Exchange.MatchChangesTarget

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Set

namespace TetrominoDeposition.Sh.Upright.MatchPort

open Exchange Exchange.Match

open Cell (AxisZ Tag)
open Shells Shells.Variables Shells.Lines

/-- The times of the four strips, without their ends. -/
def strips (r : ℝ) (i : Fin 4) : Set ℝ := Ioo (stripStart r i) (stripStart r i+stripSpan i*r)

lemma strips_lt {r : ℝ} (hr : 0 < r) (i j : Fin 4) (hij : i < j) :
    ∀ t ∈ strips r i, ∀ u ∈ strips r j, t < u := by
  intro t ht u hu
  have h1 := ht.2
  have h2 := hu.1
  fin_cases i <;> fin_cases j <;>
    first
    | exact absurd hij (by decide)
    | (simp [stripStart,stripSpan] at h1 h2; linarith)

/-- The class of a line in strips 1 and 2: the witness of A is on the left. -/
def cls : Fin 2 → Bool := ![true,false]

variable {S : Scales} {v r D₀ ξ ξ' w τ R K L δ η : ℝ} {sk sl : System}
  {qk ql : Bool → History} {ck cl : Bool → ℝ}

theorem find_lines {X Y : AxisZ} {o : ZeroOption} {p : History} {t₀ t₁ : Fin 4 → ℝ}
    {Q : Set (ℝ × Tag)} (hk : Outside S v r D₀ ξ ξ' w τ R K L δ η sk qk ck)
    (hB : 0 < S.B r) (hW : 0 < S.W r) (hY : Cutting Y)
    (hp : p.Across Y o (before (-sk.cut.1)) (before sk.rest)) {J : Bool} {g : ℝ}
    (ho : Offered sk J p.start g) (hP : Portion Q o p (strips r) t₀ t₁)
    (hin : ∀ q ∈ Q, ∃ i, q.1 ∈ strips r i)
    (hQ : ∀ t z, Launch Y t z ↔ Launch X t z ∨ (t,z) ∈ Q)
    (hX : ∀ t z, r < |t| → (Launch X t z ↔ Launch sk.axis t z))
    {κ κ' D e δs H : ℝ} {σ : Fin 4 → ℝ} {z : Bool → ℝ} {z' : ℝ}
    (hu : ∀ i, Used Q p (t₀ i))
    (hc : ∀ i, (cost v (p.restrict (before (t₀ i)) (after (t₁ i)))) ≤ (H - σ i)*S.B r)
    (hV : (cost v p) - g ≤ classCost sk v J - (∑ j, σ j - 1)*S.B r)
    {N : Fin 4 → Set (ℝ × Tag)} (hN : ∀ i, ∀ q ∈ Q, q.1 ∈ strips r i → q ∈ N i)
    (s₁ : Single S v (-(2*r)) r 1 e (σ 0) H (fun j => line₁ S v r κ sk qk ck z (cls j)) (N 0) Y)
    (s₂ : Single S v (-r) r (1/2) e (σ 1) H (fun j => line₂ S v r κ' sl ql cl z (cls j)) (N 1) Y)
    (s₃ : Single S v (r/2) r (1/2) e (σ 2) H (fun _ : Fin 1 => line₃ S v r κ' ql z') (N 2) Y)
    (s₄ : Single S v r r 1 e (σ 3) H (fun _ : Fin 1 => line₄ S v r κ qk z') (N 3) Y)
    (l₁ : Allowed D δs 1 fun j => line₁ S v r κ sk qk ck z (cls j))
    (l₂ : Allowed D δs (1/2) fun j => line₂ S v r κ' sl ql cl z (cls j))
    (l₃ : Allowed D δs (1/2) fun _ : Fin 1 => line₃ S v r κ' ql z')
    (l₄ : Allowed D δs 1 fun _ : Fin 1 => line₄ S v r κ qk z')
    {K₀ A₂ L₂ δ₂ η₂ A₀ L₀ δ₀ η₀ : ℝ}
    (hT₂ : Swaps.BoundedPaths X o v r (S.W r) (S.B r) 8 K₀ A₂ L₂ δ₂ η₂)
    (hT₀ : Swaps.BoundedPaths X o v r (S.W r) (S.B r) 8 K₀ A₀ L₀ δ₀ η₀)
    (hA₀ : 1+2*(D+(η+τ))+4*(D+e)+2*L₂ ≤ A₀) (hτ : 0 ≤ τ) (he : 0 ≤ e) (hD : 0 ≤ D) (hH : 0 ≤ H)
    (heδ : 2*e ≤ δ₀) (hDδ : (1+D)*e ≤ δ) (hDK : D+(1+D)*e ≤ K) (hDK₀ : D+(1+D)*e ≤ K₀)
    (hf : 2*((1+D)*e)+η₀ < δs) :
    ∃ i : Bool,
      Follow S v (-(2*r)) 1 e (σ 0) D r (line₁ S v r κ sk qk ck z i) p (t₀ 0) (t₁ 0) ∧
      Follow S v (-r) (1/2) e (σ 1) D r (line₂ S v r κ' sl ql cl z i) p (t₀ 1) (t₁ 1) ∧
      Follow S v (r/2) (1/2) e (σ 2) D r (line₃ S v r κ' ql z') p (t₀ 2) (t₁ 2) ∧
      Follow S v r 1 e (σ 3) D r (line₄ S v r κ qk z') p (t₀ 3) (t₁ 3) := by
  have hr := hk.pos.1
  have hI := strips_lt hr
  have b (i : Fin 4) : (stripStart r i < t₀ i ∧ t₁ i < stripStart r i+stripSpan i*r) :=
    ⟨(hP.first i).1,(hP.last i).2⟩
  have b0 : -(2*r) < t₀ 0 ∧ t₁ 0 < -(2*r)+1*r := b 0
  have b1 : -r < t₀ 1 ∧ t₁ 1 < -r+1/2*r := b 1
  have b2 : r/2 < t₀ 2 ∧ t₁ 2 < r/2+1/2*r := b 2
  have b3 : r < t₀ 3 ∧ t₁ 3 < r+1*r := b 3
  have use {a d : ℝ} (i : Fin 4) {k : ℕ} {l : Fin k → Datum}
      (hs : Single S v a r d e (σ i) H l (N i) Y) (hl : Allowed D δs d l) (hd : 0 < d)
      (h0 : a < t₀ i) (h1 : t₁ i < a+d*r) (hz : t₁ i < 0 ∨ 0 < t₀ i) :
      ∃ j, Follow S v a d e (σ i) D r (l j) p (t₀ i) (t₁ i) := by
    obtain ⟨g0,g1,j,c,c0,c1⟩ := strip_use hY hp.1 hs hl hr hd hB.le (by linarith)
      (fun q hq => (hQ _ _).mpr (.inr hq)) (fun q hq e => hN i q hq (e ▸ hP.first i)) (hP.on₀ i)
      (hP.on₁ i) (hP.le i) (hu i) h0.le h1.le hz (hc i)
    exact ⟨j,g0,g1,c,c0,c1⟩
  obtain ⟨j₁,f₁⟩ := use 0 s₁ l₁ one_pos b0.1 b0.2 (.inl (by linarith))
  obtain ⟨j₂,f₂⟩ := use 1 s₂ l₂ (by norm_num) b1.1 b1.2 (.inl (by linarith))
  obtain ⟨-,f₃⟩ := use 2 s₃ l₃ (by norm_num) b2.1 b2.2 (.inr (by linarith))
  obtain ⟨-,f₄⟩ := use 3 s₄ l₄ one_pos b3.1 b3.2 (.inr (by linarith))
  have pre := hP.before_all hI hin hQ (Z := sk.axis) fun t ht z => hX t z (by
    have := hP.le 0
    exact lt_abs.mpr (.inr (by linarith)))
  have suf := hP.after_all hI hin hQ (Z := sk.axis) fun t ht z => hX t z (by
    have := hP.le 3
    exact lt_abs.mpr (.inl (by linarith)))
  have hx := first_follow hB hk hW κ (i := cls j₁) hY hp ho f₁ rfl (l₁.1 j₁).1 b0.1.le he hDδ hDK
    (hP.on₀ 0) pre
  have hy := last_follow hB hk hW κ (i := true) hY hp f₄ (by ring) rfl (l₄.1 0).2.1
    (by linarith) he hDδ hDK (hP.on₁ 3) suf
  have hξ : 0 ≤ if cls j₁ = J then 0 else ξ := by
    split_ifs
    · exact le_rfl
    · exact hτ.trans hk.small.1
  have o₁ : |leadAt S v r κ sk qk ck (cls j₁) (-(2*r))| ≤ D := by
    have : |-leadAt S v r κ sk qk ck (cls j₁) (-(2*r))| ≤ D := (l₁.1 j₁).2.2.2
    rwa [abs_neg] at this
  have o₄ : |aft v (S.B r) κ (qk true) (2*r)| ≤ D := by
    have : |-aft v (S.B r) κ (qk true) (2*r)| ≤ D := (l₄.1 0).2.2.2
    rwa [abs_neg] at this
  have hx' := crude_outer hB.le hx o₁ hξ
  rw [← add_zero (aft v (S.B r) κ (qk true) (2*r))] at hy
  have hy' := crude_outer hB.le hy o₄ le_rfl
  have n₀ (j : Fin 4) : |t₀ j| ≤ 8*r := by
    have := hP.le j
    refine abs_le.mpr ⟨?_,?_⟩ <;> fin_cases j <;> simp at this ⊢ <;> linarith
  have n₁ (j : Fin 4) : |t₁ j| ≤ 8*r := by
    have := hP.le j
    refine abs_le.mpr ⟨?_,?_⟩ <;> fin_cases j <;> simp at this ⊢ <;> linarith
  have hj := (joins_cheap (e := e) (D := D) (a := stripStart r) (d := stripSpan) (σ := σ)
    (l := ![line₁ S v r κ sk qk ck z (cls j₁),line₂ S v r κ' sl ql cl z (cls j₂),
      line₃ S v r κ' ql z',line₄ S v r κ qk z'])
    hY hp.1 (hP.lt hI) hP.le hP.on₀ hP.on₁ hW hB.le hV hx' hy'
    (fun i => match i with | 0 => f₁ | 1 => f₂ | 2 => f₃ | 3 => f₄)
    (fun i => match i with
      | 0 => (l₁.1 j₁).2.imp_right (·.2)
      | 1 => (l₂.1 j₂).2.imp_right (·.2)
      | 2 => (l₃.1 0).2.imp_right (·.2)
      | 3 => (l₄.1 0).2.imp_right (·.2)) hDK₀ (hP.gap hI hin hQ) hT₂ n₀ n₁).1
  have hij := Follow.same_index (l := fun j => line₁ S v r κ sk qk ck z (cls j))
    (l' := fun j => line₂ S v r κ' sl ql cl z (cls j)) (δ := δs) f₁ f₂ (by ring) hY hp.1
    (hP.on₁ 0) (hP.on₀ 1) (hP.lt hI 0 1 (by decide)) (hP.gap hI hin hQ 0 1 rfl) hT₀ (n₁ 0) (n₀ 1)
    hr.le hW hDK₀ heδ (hj.trans (mul_le_mul_of_nonneg_right hA₀ hB.le)) l₁ (fun _ => rfl) hf
  subst hij
  exact ⟨cls j₁,f₁,f₂,f₃,f₄⟩

end TetrominoDeposition.Sh.Upright.MatchPort
