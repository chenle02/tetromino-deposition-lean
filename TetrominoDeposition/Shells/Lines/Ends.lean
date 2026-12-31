/-
Le Chen. A cheap path near one line starts and ends near the two faces, and has nearly
the full cost of the line. The saving of the omitted panels cancels exactly with the
adjustment of the outside parts, only the offset loses a fraction. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Lines.OneLine
public import TetrominoDeposition.Shells.Lines.Account

@[expose] public section
noncomputable section

open Function Set

namespace TetrominoDeposition.Shells.Lines

variable {X Y : Cell.AxisZ} {N : Set (ℝ × Cell.Tag)} {p : History} {a s v σ : ℝ} {K n : ℕ}
  {q : ℕ → ℝ × Cell.Tag}

/-- An outside part of m panels which is cheap after the adjustment has few panels. -/
theorem few_panels {R C L b c g : ℝ} (m : ℕ) (hb : 0 < b) (hC : 0 ≤ C) (hL : 0 ≤ L)
    (hR : 0 < R) (hCL : C*L ≤ R) (hc : -(C*L*Real.sqrt (m+2)*b) ≤ c)
    (hg : c+4*R*b*m ≤ g) : (m:ℝ) ≤ (g+2*C*L*b)/(3*R*b) := by
  have := gap m hb.le hC hL hCL hc
  rw [le_div_iff₀ (by positivity)]
  linarith

/-- The lower bound of the cost of the whole path. T is the target of the line at the end
and w its offset, both as costs, so that the target through j panels is T j/K, with
T = -σ K+w. -/
theorem full_cost (h : Listed N p n q) (cut : Cutting Y) (hp : p.Valid Y none) (m : ℕ → ℕ)
    {A O w D θ : ℝ} (hK : 0 < K) (hw : |w| ≤ D) (hm : (m n:ℝ)+1 ≤ K)
    (group : (-σ+w/K)*((m n:ℝ)-m 0+1)-A ≤
      (p.restrict (before (q 0).1) (after (q n).1)).cost v)
    (h₀ : -O ≤ (p.restrict p.first (before (q 0).1)).cost v+σ*m 0)
    (h₁ : -O ≤ (p.restrict (after (q n).1) p.last).cost v+σ*((K:ℝ)-m n-1))
    (hθ : (m 0:ℝ)+((K:ℝ)-m n-1) ≤ θ*K) :
    -(σ*K)+w-(D*θ+A+2*O) ≤ p.cost v := by
  have hs := h.whole (σ := σ) (v := v) cut hp m K
  unfold part at hs
  have hK' : (0:ℝ) < K := Nat.cast_pos.mpr hK
  set o : ℝ := (m 0:ℝ)+((K:ℝ)-m n-1) with ho
  have ho₀ : 0 ≤ o := by
    have : (0:ℝ) ≤ m 0 := Nat.cast_nonneg _
    linarith
  have hl : w/K*((m n:ℝ)-m 0+1) = w-w*(o/K) := by
    rw [ho]
    field_simp
    ring
  have hq : o/K ≤ θ := (div_le_iff₀ hK').mpr hθ
  have hq₀ : 0 ≤ o/K := div_nonneg ho₀ hK'.le
  have hb : w*(o/K) ≤ D*θ :=
    (mul_le_mul_of_nonneg_right ((le_abs_self w).trans hw) hq₀).trans
      (mul_le_mul_of_nonneg_left hq ((abs_nonneg w).trans hw))
  have hg : (-σ+w/K)*((m n:ℝ)-m 0+1) = -(σ*((m n:ℝ)-m 0+1))+(w-w*(o/K)) := by
    rw [← hl]; ring
  rw [hg] at group
  linarith

/-- The ends in time: with few omitted panels the path begins and ends near the faces. -/
theorem near_faces (h : Listed N p n q) (m : ℕ → ℕ) {t : ℝ}
    (hm₀ : (q 0).1 ≤ a+m 0*s+s) (hm₁ : a+m n*s ≤ (q n).1)
    (h₀ : ((m 0:ℝ)+1)*s ≤ t) (h₁ : ((K:ℝ)-m n)*s ≤ t) :
    time p.first ≤ a+t ∧ a+K*s-t ≤ time p.last := by
  have f₁ := Interior.time_mono (h.hit 0 n.zero_le).2.1
  have f₂ := Interior.time_mono (h.hit n le_rfl).2.2.1
  change time p.first ≤ (q 0).1 at f₁
  change (q n).1 ≤ time p.last at f₂
  exact ⟨by linarith,by linarith⟩

/-- A layer of the path lies in an outside part or in a part between two used launches. -/
theorem Listed.cover (_ : Listed N p n q) {c : Layer} (hc : p.On none c) :
    c ≤ before (q 0).1 ∨ after (q n).1 ≤ c ∨
      ∃ k < n, after (q k).1 ≤ c ∧ c ≤ before (q (k+1)).1 := by
  classical
  have key (t : ℝ) : c ≤ before t ∨ after t ≤ c := by
    rcases lt_trichotomy (time c) t with ht | ht | ht
    · exact .inl (Prod.Lex.le_iff.mpr (.inl ht))
    · rcases hc.1 with he | he | he
      · exact .inl (by rw [he,ht])
      · exact .inr (by rw [he,ht])
      · exact (he.1 rfl).elim
    · exact .inr (Prod.Lex.le_iff.mpr (.inl ht))
  rcases key (q 0).1 with h₀ | h₀
  · exact .inl h₀
  rcases key (q n).1 with hn | hn
  swap
  · exact .inr (.inl hn)
  refine .inr (.inr ?_)
  have hex : ∃ k, c ≤ before (q k).1 := ⟨n,hn⟩
  have hk := Nat.find_spec hex
  have hk0 : Nat.find hex ≠ 0 := by
    intro he
    rw [he] at hk
    exact (Diameter.splice_before_lt_after _).not_ge (h₀.trans hk)
  obtain ⟨k,he⟩ := Nat.exists_eq_succ_of_ne_zero hk0
  have hkn : k+1 ≤ n := he.symm.le.trans (Nat.find_min' hex hn)
  have hmin : ¬ c ≤ before (q k).1 := Nat.find_min hex (by omega)
  exact ⟨k,hkn,(key (q k).1).resolve_left hmin,by rw [he] at hk; exact hk⟩

end TetrominoDeposition.Shells.Lines
