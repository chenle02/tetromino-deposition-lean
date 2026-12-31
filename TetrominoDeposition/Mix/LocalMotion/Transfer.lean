/-
Le Chen. Motion test: a path read in a box. If two inputs agree within D of
the site o, a path of the first is a path of the second, or the second has a path that ends at
distance at least D from o. Widths are counted in moves of the E clocks, not in launches, so they
do not depend on the fraction.
-/
module

public import TetrominoDeposition.Mix.NoiseValue

@[expose] public section

open Function Set Filter Topology

namespace TetrominoDeposition.Mix.LocalMotion

open Graphical (Counts Time ring regular)

variable {ρ : ℝ} {n m : Counts} {w u : Noise} {a b : Time} {o : ℤ} {D : ℕ}

/-- The path that always stays. -/
lemma stay_route (hm : regular m) (ρ : ℝ) (u : Noise) (e : Bool) (a t : Time) (x : ℤ) :
    ∃ c q, NoiseRoute ρ m u a e t x c x q := by
  have fin (e : Bool) (t : Time) : {v | v ∈ window e a t ∧ ring m x v}.Finite :=
    ((hm x).2.2.2.1 t).subset fun v hv => ⟨(window_bounds hv.1).2, hv.2⟩
  suffices H : ∀ k : ℕ, ∀ (e : Bool) (t : Time), {v | v ∈ window e a t ∧ ring m x v}.ncard ≤ k →
      ∃ c q, NoiseRoute ρ m u a e t x c x q from H _ e t le_rfl
  intro k
  induction k with
  | zero =>
    intro e t hk
    have he := (ncard_eq_zero (fin e t)).mp (Nat.le_zero.mp hk)
    exact ⟨[], _, .stop fun v hv hr => (he.subset ⟨hv, hr⟩ : v ∈ (∅ : Set Time))⟩
  | succ k ih =>
    intro e t hk
    rcases ring_last hm e a t x with no | ⟨s, hs, hr, hl⟩
    · exact ⟨[], _, .stop no⟩
    · have lt : {v | v ∈ window false a s ∧ ring m x v}.ncard <
          {v | v ∈ window e a t ∧ ring m x v}.ncard := by
        refine ncard_lt_ncard ⟨fun v hv => ⟨?_, hv.2⟩, fun h => ?_⟩ (fin e t)
        · have h1 := hv.1
          have h2 := window_bounds hs
          cases e with
          | true => exact ⟨h1.1, h1.2.le.trans h2.2⟩
          | false => exact ⟨h1.1, h1.2.trans_le h2.2⟩
        · exact lt_irrefl s (h ⟨hs, hr⟩).1.2
      obtain ⟨c, q, hc⟩ := ih false s (by omega)
      exact ⟨0 :: c, _, .step hs hr hl (.inr (.inl rfl)) (by simpa using hc)⟩

/-- Two inputs with the same rings and increments of the noise on (a,b] within D of o. -/
def Agree (o : ℤ) (D : ℕ) (a b : Time) (n m : Counts) (w u : Noise) : Prop :=
  ∀ z : ℤ, |z - o| ≤ D → (∀ v ∈ Ioc a b, ring n z v ↔ ring m z v) ∧
    ∀ s ∈ Icc a b, w z s - w z a = u z s - u z a

/-- The value at the upper end, relative to the cut. -/
lemma Agree.top (h : Agree o D a b n m w u) (hw : ∀ i, IsCadlag (w i))
    (hu : ∀ i, IsCadlag (u i)) {z : ℤ} (hz : |z - o| ≤ D) {e : Bool} {t : Time} (hat : a ≤ t)
    (he : e = false → a < t) (htb : t ≤ b) :
    topValue e (w z) t - w z a = topValue e (u z) t - u z a := by
  cases e with
  | true => exact (h z hz).2 t ⟨hat, htb⟩
  | false =>
    have lt := he rfl
    have := nhdsLT_neBot_of_exists_lt ⟨a, lt⟩
    refine tendsto_nhds_unique ((left_tendsto (hw z) t).sub_const _)
      (((left_tendsto (hu z) t).sub_const (u z a)).congr' ?_)
    filter_upwards [Ioo_mem_nhdsLT lt] with s hs
    exact ((h z hz).2 s ⟨hs.1.le, hs.2.le.trans htb⟩).symm

theorem route_transfer (h : Agree o D a b n m w u) (hm : regular m) (hw : ∀ i, IsCadlag (w i))
    (hu : ∀ i, IsCadlag (u i)) {e : Bool} {t : Time} {x y : ℤ} {c : List ℤ} {q : ℝ}
    (p : NoiseRoute ρ n w a e t x c y q) (hat : a ≤ t) (he : e = false → a < t) (htb : t ≤ b)
    (hx : |x - o| ≤ D) :
    NoiseRoute ρ m u a e t x c y q ∨
      ∃ c' y' q', NoiseRoute ρ m u a e t x c' y' q' ∧ (D : ℤ) ≤ |y' - o| := by
  have inside {e : Bool} {t v : Time} (htb : t ≤ b) (hv : v ∈ window e a t) : v ∈ Ioc a b :=
    ⟨(window_bounds hv).1, (window_bounds hv).2.trans htb⟩
  induction p with
  | @stop e t x no =>
    left
    rw [h.top hw hu hx hat he htb]
    exact .stop fun v hv hr => no v hv (((h x hx).1 v (inside htb hv)).mpr hr)
  | @step e t x s c rest y q hs hr hl hc tail ih =>
    have hs' := inside htb hs
    have hr' := ((h x hx).1 s hs').mp hr
    have hl' : ∀ v ∈ window e a t, ring m x v → v ≤ s := fun v hv hv' =>
      hl v hv (((h x hx).1 v (inside htb hv)).mpr hv')
    have key : topValue e (w x) t - w x s = topValue e (u x) t - u x s := by
      have h1 := h.top hw hu hx hat he htb
      have h2 := (h x hx).2 s ⟨hs'.1.le, hs'.2⟩
      linarith
    by_cases hxc : |x + c - o| ≤ D
    · rcases ih hs'.1.le (fun _ => hs'.1) hs'.2 hxc with g | ⟨c', y', q', g, far⟩
      · left; rw [key]; exact .step hs hr' hl' hc g
      · exact .inr ⟨c :: c', y', _, .step hs hr' hl' hc g, far⟩
    · right
      obtain ⟨c', q', g⟩ := stay_route hm ρ u e a t x
      refine ⟨c', x, q', g, ?_⟩
      rcases hc with rfl | rfl | rfl <;> rw [abs_le] at hx hxc <;> rw [le_abs] <;> omega

end TetrominoDeposition.Mix.LocalMotion
