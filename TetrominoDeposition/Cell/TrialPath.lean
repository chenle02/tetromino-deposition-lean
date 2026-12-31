/-
Le Chen. A stopped change of Bernoulli retention probabilities. For the fixed-fraction meeting
bound, Chapter 13. Finite trial representation.
-/
module

public import TetrominoDeposition.Cell.TrialBound

@[expose] public section
noncomputable section

namespace TetrominoDeposition.Cell.Retention

variable {δ : ℝ} {x : State} {L : List Rule} {l : List Trial}

lemma ordinary_bits (δ : ℝ) (x : State) (hl : l.length = L.length) :
    (run δ false L x l).past.reverse = x.past.reverse ++ l.map Prod.fst := by
  induction L generalizing x l with
  | nil =>
    have he : l = [] := List.length_eq_zero_iff.mp hl
    simp [he,run]
  | cons e L ih =>
    cases l with
    | nil => simp at hl
    | cons b l =>
      rw [run,ih _ (Nat.succ.inj hl)]
      simp [advance]

lemma respects_path (δ : ℝ) (x : State) (hl : l.length = L.length) :
    ∃ out, (run δ true L x l).past.reverse = x.past.reverse ++ out ∧
      respects ((run δ true L x l).density < 2) L x.past l out := by
  induction L generalizing l x with
  | nil =>
    have he : l = [] := List.length_eq_zero_iff.mp hl
    exact ⟨[],by simp [run],by simp [he,respects]⟩
  | cons e L ih =>
    cases l with
    | nil => simp at hl
    | cons b l =>
      let a := b.1 || (true && active e x && b.2)
      obtain ⟨ys,hy,hr⟩ := ih (advance δ e x a) (Nat.succ.inj hl)
      refine ⟨a::ys,?_,?_⟩
      · rw [run,hy]
        simp [advance]
      · refine ⟨fun hb => by simp [a,hb],?_,hr⟩
        intro hn he hb
        have hx : x.density < 2 := by
          by_contra! hx
          rw [frozen δ true (e::L) (b::l) hx] at hn
          exact hn.not_ge hx
        simp [a,active,hx,he,hb]

lemma trial_path (hd : 0 ≤ δ) (hd' : δ ≤ 1) (hl : l.length = L.length) :
    let O := run δ false L initial
    let A := run δ true L initial
    0 ≤ (O l).density ∧ (O l).density ≤ 4 ∧
    0 ≤ (A l).density ∧ (A l).density ≤ 4 ∧
    (O l).past.reverse = l.map Prod.fst ∧
    respects ((A l).density < 2) L [] l (A l).past.reverse := by
  intro O A
  have h : 0 ≤ initial.density ∧ initial.density ≤ 4 := by norm_num [initial]
  have ho := run_bound hd hd' false L l h
  have ha := run_bound hd hd' true L l h
  obtain ⟨out,he,hr⟩ := respects_path δ initial hl
  change (A l).past.reverse = out at he
  exact ⟨ho.1,ho.2,ha.1,ha.2,ordinary_bits δ initial hl,he.symm ▸ hr⟩

end TetrominoDeposition.Cell.Retention
