/-
Le Chen. T:sh-order, I10f. Following a path on a grid and back. Book, Chapters 16 and 20.
Based on Shells.Repeat.Track, with bar rewards in book units.
-/
module

public import TetrominoDeposition.Sh.UprightRepeatProofStep
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section

open Set Finset

namespace TetrominoDeposition.Sh.Upright.Repetition

open Shells

open Cell (AxisZ)
open Shells.Repeat (Graph Reads Sparse Ok join_pieces)
open Variables (cut_endpoints join_endpoints)
open CuttingPlanarity (cutting)

/-- The states x are read from the clocks X on the first n cells of the mesh τ
of width at most Δ, at the sites of J. -/
structure Matches (X : AxisZ) (τ : ℕ → ℝ) (Δ : ℝ) (n : ℕ) (J : Finset ℤ)
    (x : ℕ → ↥J → Fin 3) : Prop where
  step : ∀ l < n, τ l < τ (l+1) ∧ τ (l+1) - τ l = Δ
  read : ∀ l < n, ∀ y : ↥J, Reads X (τ l) (τ (l+1)) y (x l y)
  quiet : ∀ l < n, ∀ z, ¬ Launch X (τ l) z

variable {X : AxisZ} {τ : ℕ → ℝ} {Δ v ρ : ℝ} {n m : ℕ} {J : Finset ℤ} {x : ℕ → ↥J → Fin 3}
  {p : History} {y z : ℤ}

lemma Matches.mono (h : Matches X τ Δ n J x) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ n) :
    τ i ≤ τ j := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih => exact (ih (by omega)).trans (h.step j (by omega)).1.le

lemma cost_last {G : Graph ↥J (Fin 3)} {q : ℕ → ↥J} {i j : ℕ} (h : i ≤ j) :
    G.cost x q i (j+1) = G.cost x q i j + G.w (x j (q j)) (q j) (q (j+1)) := by
  rw [Graph.cost, Finset.sum_Ico_succ_top h]; rfl

/-- A path that stays in J gives a path in the graph through its sites at the
times of the mesh. -/
theorem track_down (h : Matches X τ Δ n J x) (hm : m ≤ n)
    (hs : ∀ l < n, Sparse X (τ l) (τ (l+1)) (J : Set ℤ))
    (hp : Endpoints X none (before (τ 0)) (before (τ m)) y z p)
    (hJ : p.Confined none (J : Set ℤ)) (hρ : BarrierAtMost v ρ p) :
    ∃ q : ℕ → ↥J, (∀ l ≤ m, (q l : ℤ) = p.site (before (τ l))) ∧
      (cells J (v*Δ)).Follows x q 0 m ∧ (cells J (v*Δ)).Peak x q 0 m ρ := by
  classical
  have hc := cutting X
  have on : ∀ l ≤ m, p.On none (before (τ l)) := fun l hl =>
    ⟨.inl rfl, hp.1.2.1.trans_le (before_mono (h.mono (Nat.zero_le _) (hl.trans hm))),
      (before_mono (h.mono hl hm)).trans_eq hp.1.2.2.symm⟩
  let q : ℕ → ↥J := fun l =>
    if hl : l ≤ m then ⟨p.site (before (τ l)), hJ _ (on l hl)⟩
    else ⟨p.site (before (τ 0)), hJ _ (on 0 (Nat.zero_le _))⟩
  have hq : ∀ l ≤ m, (q l : ℤ) = p.site (before (τ l)) := fun l hl => by
    simp only [q, dite_eq_left hl]
  have one : ∀ l < m, Ok (x l (q l)) (q l) (q (l+1)) ∧
      charge (v*Δ) (x l (q l)) (q l) (q (l+1)) ≤
        cost v (p.restrict (before (τ l)) (before (τ (l+1)))) := by
    intro l hl
    have e1 := h.step l (hl.trans_le hm)
    have k := cut_endpoints hc hp.1.1 (on l hl.le) (on (l+1) hl) (before_mono e1.1.le)
    rw [← hq l hl.le, ← hq (l+1) hl] at k
    rw [← e1.2]
    refine step_down (h.quiet l (hl.trans_le hm)) (hs l (hl.trans_le hm))
      (h.read l (hl.trans_le hm) _) k ?_
    intro d hd
    have h1 : before (τ l) ≤ d := hd.2.1
    have h2 : d ≤ before (τ (l+1)) := hd.2.2
    rw [(hc.1 p none hp.1.1 _ _ (.inl rfl) (.inl rfl)
      ⟨(on l hl.le).2.1, before_mono e1.1.le, (on (l+1) hl).2.2⟩).2 d ⟨h1, h2⟩]
    exact hJ d ⟨hd.1, (on l hl.le).2.1.trans h1, h2.trans (on (l+1) hl).2.2⟩
  have sum : ∀ i j, i ≤ j → j ≤ m → (cells J (v*Δ)).cost x q i j ≤
      cost v (p.restrict (before (τ i)) (before (τ j))) := by
    intro i j hij
    induction j, hij using Nat.le_induction with
    | base =>
      intro hj
      have k := (cut_endpoints hc hp.1.1 (on i hj) (on i hj) le_rfl).1.1
      have k3 : (p.restrict (before (τ i)) (before (τ i))).steps = [] := by
        rw [List.eq_nil_iff_forall_not_mem]
        intro d hd
        have := CuttingPlanarity.step_bounds k hd
        exact absurd (this.1.trans_le this.2) (lt_irrefl _)
      have k4 : pay (p.restrict (before (τ i)) (before (τ i))) = 0 := by
        simp [pay, Bar.historyReward, k3]
      have k5 : (p.restrict (before (τ i)) (before (τ i))).duration = 0 := sub_self _
      rw [Graph.cost, Finset.Ico_self, Finset.sum_empty, cost, k4, k5]
      simp
    | succ j hj ih =>
      intro hj'
      rw [cost_last hj, Ordinary.cut_sum additive hc hp.1.1 (on i (by omega)) (on j (by omega)) (on (j+1) hj')
        (before_mono (h.mono hj (by omega))) (before_mono (h.step j (by omega)).1.le) v]
      exact add_le_add (ih (by omega)) (one j (by omega)).2
  refine ⟨q, hq, fun l _ hl => (one l hl).1, hρ.1, fun i j _ hij hj => (sum i j hij hj).trans ?_⟩
  exact hρ.2 _ _ (on i (hij.trans hj)) (on j hj) (before_mono (h.mono hij (hj.trans hm)))

/-- A path in the graph is followed on the clocks. Its subcosts exceed those of
the graph by at most the price of waiting for two cells. -/
theorem track_up (hX : RegularAxis X) (hv : 0 ≤ v) (hΔ : 0 ≤ Δ) (h : Matches X τ Δ n J x)
    {q : ℕ → ↥J} (hm : m ≤ n) (hq : (cells J (v*Δ)).Follows x q 0 m) :
    ∃ p, Endpoints X none (before (τ 0)) (before (τ m)) (q 0) (q m) p ∧
      (∀ s, p.On none s → ∃ i ≤ m, cost v (p.restrict s (before (τ m))) ≤
        (cells J (v*Δ)).cost x q i m + v*Δ) ∧
      ∀ s u, p.On none s → p.On none u → s ≤ u → ∃ i j, i ≤ j ∧ j ≤ m ∧
        cost v (p.restrict s u) ≤ (cells J (v*Δ)).cost x q i j + 2*(v*Δ) := by
  have hc := cutting X
  have hvΔ : 0 ≤ v*Δ := mul_nonneg hv hΔ
  have zero : ∀ i, (cells J (v*Δ)).cost x q i i = 0 := fun i => by
    rw [Graph.cost, Finset.Ico_self, Finset.sum_empty]
  induction m with
  | zero =>
    obtain ⟨p, hp, -⟩ := stay hX (a := before (τ 0)) (b := before (τ 0)) (.inl rfl) (.inl rfl)
      le_rfl (q 0) v
    have hk := peak_duration (L := Δ) hv hp (by rw [sub_self]; exact hΔ) hΔ
    refine ⟨p, hp, fun s hs => ⟨0, le_rfl, ?_⟩, fun s u hs hu hsu => ⟨0, 0, le_rfl, le_rfl, ?_⟩⟩
    · rw [zero, zero_add]
      have hl : p.On none (before (τ 0)) := ⟨.inl rfl, hp.1.2.1.le, hp.1.2.2.ge⟩
      exact hk.2 _ _ hs hl (hs.2.2.trans_eq hp.1.2.2)
    · rw [zero, zero_add]
      linarith [hk.2 _ _ hs hu hsu]
  | succ m ih =>
    obtain ⟨p, hp, tail, all⟩ := ih (by omega) fun l h1 h2 => hq l h1 (by omega)
    have e1 := h.step m (by omega)
    obtain ⟨p', hp', hcost⟩ := step_up hX e1.1 (h.read m (by omega) (q m))
      (hq m (Nat.zero_le _) (by omega))
    rw [e1.2] at hcost
    have hk := peak_duration (L := Δ) hv hp' (by change τ (m+1) - τ m ≤ Δ; exact e1.2.le) hΔ
    obtain ⟨hj, hf, hl, hab, hbc, la, lb, lc, eq, left, right⟩ := join_pieces hc hp hp'
    have onp : ∀ {s}, (p.join p').On none s → s ≤ before (τ m) → p.On none s := fun hs h1 =>
      ⟨hs.1, hp.1.2.1.trans_le (hf.symm.trans_le hs.2.1), h1.trans_eq hp.1.2.2.symm⟩
    have onp' : ∀ {s}, (p.join p').On none s → before (τ m) ≤ s → p'.On none s := fun hs h1 =>
      ⟨hs.1, hp'.1.2.1.trans_le h1, (hs.2.2.trans_eq hl).trans_eq hp'.1.2.2.symm⟩
    have mid : (p.join p').On none (before (τ m)) := ⟨lb, hf.trans_le hab, hbc.trans_eq hl.symm⟩
    have fin : (p.join p').On none (before (τ (m+1))) :=
      ⟨lc, hf.trans_le (hab.trans hbc), hl.ge⟩
    refine ⟨p.join p', join_endpoints hc hp hp', ?_, ?_⟩
    · intro s hs
      rcases le_total s (before (τ m)) with h1 | h1
      · obtain ⟨i, hi, hle⟩ := tail s (onp hs h1)
        refine ⟨i, by omega, ?_⟩
        rw [Ordinary.cut_sum additive hc hj hs mid fin h1 hbc v, left s _ (hf.symm.trans_le hs.2.1) h1 le_rfl, eq,
          cost_last hi]
        have : cost v p' ≤ (cells J (v*Δ)).w (x m (q m)) (q m) (q (m+1)) := hcost
        linarith
      · refine ⟨m+1, le_rfl, ?_⟩
        rw [zero, zero_add, right s _ h1 (hs.2.2.trans_eq hl) le_rfl]
        exact hk.2 _ _ (onp' hs h1) (onp' fin hbc) (hs.2.2.trans_eq hl)
    · intro s u hs hu hsu
      rcases le_total u (before (τ m)) with h1 | h1
      · obtain ⟨i, j, hij, hj', hle⟩ := all s u (onp hs (hsu.trans h1)) (onp hu h1) hsu
        refine ⟨i, j, hij, by omega, ?_⟩
        rwa [left s u (hf.symm.trans_le hs.2.1) hsu h1]
      rcases le_total (before (τ m)) s with h2 | h2
      · refine ⟨m+1, m+1, le_rfl, le_rfl, ?_⟩
        rw [zero, zero_add, right s u h2 hsu (hu.2.2.trans_eq hl)]
        linarith [hk.2 _ _ (onp' hs h2) (onp' hu h1) hsu]
      · obtain ⟨i, hi, hle⟩ := tail s (onp hs h2)
        refine ⟨i, m, hi, by omega, ?_⟩
        rw [Ordinary.cut_sum additive hc hj hs mid hu h2 h1 v, left s _ (hf.symm.trans_le hs.2.1) h2 le_rfl,
          right _ u le_rfl h1 (hu.2.2.trans_eq hl)]
        linarith [hk.2 _ _ (onp' mid le_rfl) (onp' hu h1) h1]

/-- The same for the greatest subcost. -/
theorem track_peak (hX : RegularAxis X) (hv : 0 ≤ v) (hΔ : 0 ≤ Δ) (h : Matches X τ Δ n J x)
    {q : ℕ → ↥J} (hm : m ≤ n) (hq : (cells J (v*Δ)).Follows x q 0 m)
    (hρ : (cells J (v*Δ)).Peak x q 0 m ρ) :
    ∃ p, Endpoints X none (before (τ 0)) (before (τ m)) (q 0) (q m) p ∧
      BarrierAtMost v (ρ+2*(v*Δ)) p := by
  obtain ⟨p, hp, -, all⟩ := track_up hX hv hΔ h hm hq
  refine ⟨p, hp, add_nonneg hρ.1 (by positivity), fun s u hs hu hsu => ?_⟩
  obtain ⟨i, j, hij, hj, hle⟩ := all s u hs hu hsu
  linarith [hρ.2 i j (Nat.zero_le _) hij hj]

end TetrominoDeposition.Sh.Upright.Repetition
