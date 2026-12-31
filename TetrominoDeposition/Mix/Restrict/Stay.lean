/-
Le Chen. A path that stays, and one clock interval at a fixed site. A
path that never moves collects every mark at its site, so in sticky units it earns at least
the S noise there. Book, proof of L:mix-local, the cost Z_k(x).
-/
module

public import TetrominoDeposition.Mix.ReturnWindow
public import TetrominoDeposition.Ages.SlabCut
public import TetrominoDeposition.Endgame.LocalWindow

@[expose] public section
noncomputable section

open MeasureTheory Function Set
open scoped NNReal

namespace TetrominoDeposition.Mix.Restrict

open Graphical Cell Bridge
open Ages (Diagram)
open Endgame (Cut Within distance)

variable {n : Counts} {b : Bits}

/-- The path that never moves, with its weight. -/
lemma still_route (hn : regular n) (a : Time) (x : ℤ) : ∀ (k : ℕ) (e : Bool) (t : Time),
    seen e (n x) t = k → a ≤ t → (e = false → a < t) →
      ∃ l z, Route n (marks b) a x (window e a t) l x z ∧ (∀ j ∈ l, j = (0:ℤ)) ∧
        (k:ℤ) - n x a ≤ z := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro e t hk hat he
    rcases last_or_none hn (marks b) x (w := window e a t) (t := t)
      (fun v hv => (mem_window.mp hv).2.1) with no | ⟨u,i,g,l⟩
    · refine ⟨[],0,.stop no,by simp,?_⟩
      rw [← hk, seen_same hn hat he fun v hv hr => no v hv (cover_iff.mpr hr), sub_self]
    · have hr := cover_iff.mp l.covers
      have hu := (mem_window.mp l.mem).1
      have hlast := seen_last hn l.mem fun v hv hg => l.maximal v hv (cover_iff.mpr hg)
      have hj : n x u = leftLim (n x) u + 1 := ((hn x).2.2.2.2 u hr).1
      obtain ⟨cs,z,hz,h0s,hz'⟩ := ih (leftLim (n x) u) (by
        rw [← hk, hlast, hj]; exact Nat.lt_succ_self _)
        false u rfl hu.le fun _ => hu
      have hf := l.fire
      have hh := l.hit
      rw [← hf.2] at hh
      have hi : i = x := by simpa [marks, (cell_data _).1, sub_eq_zero, eq_comm] using hh
      subst hi
      obtain ⟨-,hr2,hw⟩ := cell_data (b (i, leftLim (n i) u))
      have h0 : (0:ℤ) ∈ readers g := by
        rw [← hf.2, marks, hr2]; split <;> simp
      have h1 : weight g (i-i) 0 = 1 := by
        rw [← hf.2, sub_self]
        exact (hw 0 (by rw [hr2]; split <;> simp)).trans (by simp)
      refine ⟨0::cs,1+z,?_,?_,?_⟩
      · rw [← h1]
        exact .step l.mem l.fire l.hit l.maximal h0 (by simpa [window] using hz)
      · simpa using h0s
      · rw [← hk, hlast, hj]
        push_cast
        linarith

/-- The restricted height is at least the old height plus the marks at the site. -/
lemma limited_marks (hn : good n) {r : ℝ} (hr : 0 ≤ r) (k : Cut) (s : Time) (y : ℤ)
    (F : Profile ℝ) : F y + ((n y s : ℝ) - n y 0) ≤ Endgame.limited k y r n b s F := by
  obtain ⟨l,z,h,h0,hz⟩ := still_route (b := b) hn.1 0 y _ true s rfl bot_le (by simp)
  have hroute : (l,y,z) ∈ routes n (marks b) 0 s y := by
    change Route n (marks b) 0 y (Ioc 0 s) l y z
    simpa [window] using h
  have hw : Within k y r (l,y,z) := by
    cases k with
    | start => simpa [Within,distance] using hr
    | path =>
      intro a c he
      have eq : a.sum = 0 := List.sum_eq_zero fun j hj =>
        h0 j (by rw [show l = a ++ c from he]; exact List.mem_append_left _ hj)
      simpa [eq,distance] using hr
  have h1 := (Endgame.limited_max (b := b) hn hr k s y F).2 (mem_image_of_mem _ ⟨hroute,hw⟩)
  refine le_trans ?_ h1
  have h2 : ((n y s : ℤ) : ℝ) - ((n y 0 : ℤ) : ℝ) ≤ z := by exact_mod_cast hz
  simp only [Endgame.offer]
  push_cast at h2
  linarith

universe v

variable {S : Type v} [MeasurableSpace S] (X : Diagram S) {ω : S}

lemma clock_zero : clock X 0 = 0 := (clock X).map_bot

/-- The number of marks at a site in a sticky interval pays the S noise. -/
lemma marks_noise (hn : regular (X.N ω)) {a t : Time} (hat : a ≤ t) (x : ℤ) :
    sNoise X ω x t - sNoise X ω x a ≤
      X.d * ((X.N ω x (clock X t) : ℝ) - X.N ω x (clock X a)) - X.drift * ((t:ℝ) - a) := by
  obtain ⟨h1,h2⟩ := decomposition (X.N ω) hn (X.B ω)
  have hm := ((h2 true).1 x).2.1 ((clock X).monotone hat)
  have e1 := h1 x (clock X t)
  have e2 := h1 x (clock X a)
  have h3 : (stream false (X.N ω) (X.B ω) x (clock X t) : ℝ) -
      stream false (X.N ω) (X.B ω) x (clock X a) ≤
      (X.N ω x (clock X t) : ℝ) - X.N ω x (clock X a) := by
    have : (stream false (X.N ω) (X.B ω) x (clock X t) : ℤ) -
      stream false (X.N ω) (X.B ω) x (clock X a) ≤
      (X.N ω x (clock X t) : ℤ) - X.N ω x (clock X a) := by omega
    exact_mod_cast this
  have h4 := mul_le_mul_of_nonneg_left h3 X.d_pos.le
  simp only [sNoise, clock_eq]
  linarith

/-- A route in physical time is at most the score between its ends. -/
lemma route_score (hn : good (X.N ω)) {a p : Time} {x y : ℤ} {k : ℤ}
    (hk : k ∈ weightsAt (X.N ω) (marks (X.B ω)) (clock X a) (clock X (a+p)) x y) :
    ∃ q, X.HasScore a p 0 x y ω q ∧ X.d * k - X.drift * p ≤ q := by
  have hle : clock X a ≤ clock X (a+p) := (clock X).monotone le_self_add
  have up := best_weight hn hle hk
  obtain ⟨j,hj⟩ := WithBot.ne_bot_iff_exists.mp (ne_bot_of_le_ne_bot WithBot.coe_ne_bot up)
  have kj : (k:ℝ) ≤ j := by
    rw [← hj] at up
    exact_mod_cast WithBot.coe_le_coe.mp up
  refine ⟨X.d * j - X.drift * p,⟨j,?_,by simp⟩,?_⟩
  · rw [slab_val]
    exact hj.symm
  · linarith [mul_le_mul_of_nonneg_left kj X.d_pos.le]

end TetrominoDeposition.Mix.Restrict
