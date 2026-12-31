/-
Le Chen. The second conclusion for one path, from the bounds of the groups, of the parts
that leave a tube and of the two outside parts. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Lines.Whole

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Shells.Lines

open Cell (AxisZ Tag)
open Variables (Scales)

variable {S : Scales} {v a s r d t g δ D e s₀ H σ : ℝ} {K k₀ : ℕ} {l : Fin k₀ → Datum}
  {Y : AxisZ} {p : History} {N : Set (ℝ × Tag)} {n : ℕ} {q : ℕ → ℝ × Tag} {m : ℕ → ℕ}

theorem Listed.panel_le (h : Listed N p n q) (hs : 0 < s)
    (hm : ∀ i ≤ n, m i < K ∧ a+m i*s ≤ (q i).1 ∧ (q i).1 < a+m i*s+s) {i j : ℕ}
    (hij : i ≤ j) (hj : j ≤ n) : m i ≤ m j := by
  have h₀ := h.le hij hj
  have h₁ := (hm i (hij.trans hj)).2.1
  have h₂ := (hm j hj).2.2
  have h₃ : (m i:ℝ)*s < (m j+1)*s := by linarith
  have h₄ : (m i:ℝ) < m j+1 := lt_of_mul_lt_mul_right h₃ hs.le
  have h₅ : m i < m j+1 := by exact_mod_cast h₄
  omega

/-- The second conclusion for a path with the used launches q 0, …, q n in the panels
m 0, …, m n. The bounds are A for a group, O for an outside part from below, M for a part
that leaves a tube; ρ and τ bound the range and the duration of an outside part. -/
theorem Listed.single (h : Listed N p n q) (cut : Cutting Y) (hp : p.Valid Y none)
    (hr : 0 < r) (hW : 0 < S.W r) (hB : 0 < S.B r) (hd : 0 < d) (ht : 0 < t) (hK : 0 < K)
    (hs : s = r*t) (hKd : (K:ℝ)*t = d) (hD : 0 ≤ D) (hl : Allowed D δ d l)
    (hσ : σ*K = s₀*S.B r) (h₀ : before a ≤ p.first) (h₁ : p.last ≤ after (a+d*r))
    (hm : ∀ i ≤ n, m i < K ∧ a+m i*s ≤ (q i).1 ∧ (q i).1 < a+m i*s+s) {A O M ρ τ : ℝ}
    (hρ : 0 ≤ ρ) (hτ : 0 ≤ τ) (hM : D*S.B r+A ≤ M)
    (group : ∀ i j, i ≤ j → j ≤ n → ∀ z,
      Inside a s (tube (S.W r) g d t (l z)) K p (before (q i).1) (after (q j).1) →
        (-σ+(l z).2.2*S.B r/K)*((m j:ℝ)-m i+1)-A ≤
          (p.restrict (before (q i).1) (after (q j).1)).cost v)
    (single : ∀ i ≤ n, OneLine a s (fun z => tube (S.W r) g d t (l z)) K p q i i)
    (dear : ∀ k < n, ∀ z, p.site (before (q (k+1)).1) ∈ tube (S.W r) g d t (l z) (m (k+1)) →
      (∃ b, IsLayer none b ∧ before (q k).1 ≤ b ∧ b ≤ before (q (k+1)).1 ∧
        ∃ m' < K, before (a+m'*s) ≤ b ∧ b ≤ before (a+m'*s+s) ∧
          p.site b ∉ tube (S.W r) g d t (l z) m') → M ≤ rest p v σ q m k)
    (low₀ : -O ≤ (p.restrict p.first (before (q 0).1)).cost v+σ*m 0)
    (low₁ : -O ≤ (p.restrict (after (q n).1) p.last).cost v+σ*((K:ℝ)-m n-1))
    (outer₀ : (p.restrict p.first (before (q 0).1)).cost v+σ*m 0 ≤ H*S.B r+O+(D*S.B r+A) →
      ((m 0:ℝ)+1)*s ≤ τ*r ∧ ∀ b, p.On none b → b ≤ before (q 0).1 →
        |(p.site b:ℝ)-p.site (before (q 0).1)| ≤ ρ*S.W r)
    (outer₁ : (p.restrict (after (q n).1) p.last).cost v+σ*((K:ℝ)-m n-1) ≤
        H*S.B r+O+(D*S.B r+A) →
      ((K:ℝ)-m n)*s ≤ τ*r ∧ ∀ b, p.On none b → after (q n).1 ≤ b →
        |(p.site b:ℝ)-p.site (after (q n).1)| ≤ ρ*S.W r)
    (hdear : H*S.B r+2*O+2*(D*S.B r+A) < M) (hτe : τ ≤ e) (he : ρ+(g+D*t)+D*τ ≤ e)
    (hcost : D*S.B r*(2*τ/d)+A+2*O ≤ e*S.B r) (hc : p.cost v ≤ (-s₀+H)*S.B r) :
    time p.first ≤ a+e*r ∧ a+(d-e)*r ≤ time p.last ∧
      ∃ i, Near S a r d e (l i) p ∧ (-s₀+(l i).2.2-e)*S.B r ≤ p.cost v := by
  have hs' : 0 < s := by rw [hs]; positivity
  have hend : (K:ℝ)*s = d*r := by rw [hs,← hKd]; ring
  have hle {i : ℕ} (hi : i ≤ n) : (m i:ℝ)+1 ≤ K := by exact_mod_cast (hm i hi).1
  have hoff (z : Fin k₀) : |(l z).2.2*S.B r| ≤ D*S.B r := by
    rw [abs_mul,abs_of_pos hB]
    exact mul_le_mul_of_nonneg_right (hl.1 z).2.2.2 hB.le
  obtain ⟨⟨z,hz⟩,-,c₀,c₁⟩ := cheap_one_line (σ := σ) (v := v) (O := O) (W := H*S.B r) h cut hp m hM
    (fun i j hij hj ⟨z,hz⟩ => by
      have h₂ : (m i:ℝ) ≤ m j := by exact_mod_cast h.panel_le hs' hm hij hj
      have h₃ := hle hj
      have h₄ : (0:ℝ) ≤ m i := Nat.cast_nonneg _
      exact part_low (hoff z) (by linarith) (by linarith) (group i j hij hj z hz))
    single dear (fun i hi => ⟨(hm i hi).1,(hm i hi).2.1,(hm i hi).2.2.le⟩) low₀ low₁
    (by linarith) hdear
  obtain ⟨u₀,r₀⟩ := outer₀ c₀
  obtain ⟨u₁,r₁⟩ := outer₁ c₁
  obtain ⟨-,p₀,p₀'⟩ := hm 0 n.zero_le
  obtain ⟨-,p₁,p₁'⟩ := hm n le_rfl
  have hτr := mul_le_mul_of_nonneg_right hτe hr.le
  have t₀ := Interior.time_mono h₀
  have t₁ := Interior.time_mono h₁
  change a ≤ time p.first at t₀
  change time p.last ≤ a+d*r at t₁
  have hm₀ : (0:ℝ) ≤ m 0*s := by positivity
  have hmn := mul_le_mul_of_nonneg_right (hle le_rfl) hs'.le
  obtain ⟨f₀,f₁⟩ := near_faces h m p₀'.le p₁ u₀ u₁
  refine ⟨by linarith,by linarith,z,?_,?_⟩
  · exact h.near hr hW hd hs ht (hl.1 z).2.2.1 hD hρ hτ hz (by linarith) (by linarith)
      (by linarith) (by linarith) r₀ r₁ he
  · have hθ : (m 0:ℝ)+((K:ℝ)-m n-1) ≤ 2*τ/d*K := by
      have h₂ : ((m 0:ℝ)+((K:ℝ)-m n-1))*s ≤ 2*τ/d*K*s := by
        have : 2*τ/d*K*s = 2*(τ*r) := by
          rw [mul_assoc,hend]; field_simp
        rw [this]
        linarith
      exact le_of_mul_le_mul_right h₂ hs'
    have h₃ := full_cost h cut hp m hK (hoff z) (hle le_rfl) (group 0 n n.zero_le le_rfl z hz)
      low₀ low₁ hθ
    rw [hσ] at h₃
    linarith

end TetrominoDeposition.Shells.Lines
