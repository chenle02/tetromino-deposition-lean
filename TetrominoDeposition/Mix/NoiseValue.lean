/-
Le Chen. The finite tree behind one height. The value at a site is read from the
last ring in a window and the three values just before it. Every trajectory agrees with it,
and it is the largest over the finitely many backward paths.
-/
module

public import TetrominoDeposition.Mix.NoiseTarget
public import TetrominoDeposition.Graphical.Depth

@[expose] public section
noncomputable section

open Function Filter Set
open scoped NNReal Topology

namespace TetrominoDeposition.Mix

open Graphical (Counts Time Profile ring regular good chain)

variable {r : ℝ} {n : Counts} {w : Noise} {a s t u : Time} {g : Profile ℝ} {e : Bool}
  {x c : ℤ} {y z : ℝ} {h : ℤ → Time → ℝ}

/-- The value at x at the upper end of the window, started from the heights g at the cut a. -/
inductive NoiseValue (r : ℝ) (n : Counts) (w : Noise) (a : Time) (g : Profile ℝ) :
    Bool → Time → ℤ → ℝ → Prop
  | stop {e : Bool} {t : Time} {x : ℤ} (none : ∀ v ∈ window e a t, ¬ ring n x v) :
      NoiseValue r n w a g e t x (g x + (topValue e (w x) t - w x a))
  | step {e : Bool} {t : Time} {x : ℤ} {u : Time} (hu : u ∈ window e a t) (hit : ring n x u)
      (last : ∀ v ∈ window e a t, ring n x v → v ≤ u) (v : ℤ → ℝ)
      (child : ∀ c : ℤ, c = -1 ∨ c = 0 ∨ c = 1 → NoiseValue r n w a g false u (x + c) (v c)) :
      NoiseValue r n w a g e t x
        (topValue e (w x) t - w x u + max (v 0 + r) (max (v (-1)) (v 1)))

lemma window_bounds (hu : u ∈ window e a t) : a < u ∧ u ≤ t := by
  cases e
  · exact ⟨hu.1, hu.2.le⟩
  · exact hu

lemma open_lt (hu : u ∈ window e a t) (he : e = false) : u < t := by
  subst he
  exact hu.2

/-- Above the last ring of a window there is none. -/
lemma after_last (hu : u ∈ window e a t) (last : ∀ v ∈ window e a t, ring n x v → v ≤ u) :
    ∀ v ∈ window e u t, ¬ ring n x v := by
  intro v hv hr
  refine (window_bounds hv).1.not_ge (last v ?_ hr)
  have := (window_bounds hu).1.trans (window_bounds hv).1
  cases e
  · exact ⟨this, hv.2⟩
  · exact ⟨this, hv.2⟩

/-- A window holds a last ring or none. -/
lemma ring_last (hn : regular n) (e : Bool) (a t : Time) (x : ℤ) :
    (∀ v ∈ window e a t, ¬ ring n x v) ∨
      ∃ u ∈ window e a t, ring n x u ∧ ∀ v ∈ window e a t, ring n x v → v ≤ u := by
  have hf : {v | v ∈ window e a t ∧ ring n x v}.Finite :=
    ((hn x).2.2.2.1 t).subset fun v hv => ⟨(window_bounds hv.1).2, hv.2⟩
  rcases eq_empty_or_nonempty {v | v ∈ window e a t ∧ ring n x v} with h | h
  · exact .inl fun v hv hr => (h.subset ⟨hv, hr⟩ : v ∈ (∅ : Set Time))
  · obtain ⟨u, hu, hm⟩ := hf.exists_maximalFor id _ h
    refine .inr ⟨u, hu.1, hu.2, fun v hv hr => ?_⟩
    rcases le_total v u with q | q
    · exact q
    · exact hm ⟨hv, hr⟩ q

theorem value_exists (hn : good n) (r : ℝ) (w : Noise) (g : Profile ℝ) (e : Bool)
    (a t : Time) (x : ℤ) : ∃ y, NoiseValue r n w a g e t x y := by
  obtain ⟨k, hk⟩ := Graphical.depth_window hn x a (w := window e a t) (t := t)
    fun _ => window_bounds
  generalize k + 1 = k at hk
  induction k generalizing e t x with
  | zero => exact (hk trivial).elim
  | succ k ih =>
    rcases ring_last hn.1 e a t x with no | ⟨u, hu, hr, hl⟩
    · exact ⟨_, .stop no⟩
    have ex : ∀ c : ℤ, ∃ y, c = -1 ∨ c = 0 ∨ c = 1 → NoiseValue r n w a g false u (x + c) y := by
      intro c
      by_cases hc : c = -1 ∨ c = 0 ∨ c = 1
      · obtain ⟨y, hy⟩ := ih false u (x + c) fun q => hk
          ⟨u, hu, 0, by simp, by simpa using hr, c, by simp; omega, by simpa [window] using q⟩
        exact ⟨y, fun _ => hy⟩
      · exact ⟨0, fun q => (hc q).elim⟩
    choose v hv using ex
    exact ⟨_, .step hu hr hl v hv⟩

/-- Without a ring the count does not move. -/
lemma quiet_count (hn : regular n) (hst : s ≤ t) (q : ∀ v ∈ Ioc s t, ¬ ring n x v) :
    n x s = n x t := by
  refine ((hn x).2.1 hst).antisymm (le_of_not_gt fun hlt => ?_)
  exact q _ ⟨Graphical.before_arrival hn hlt le_rfl, Graphical.arrival_horizon n x t _⟩
    (Graphical.arrival_spec hn hlt).1

lemma count_quiet (hn : regular n) (he : n x s = n x t) : ∀ v ∈ Ioc s t, ¬ ring n x v := by
  intro v hv hr
  have h₁ := (hn x).2.1.le_leftLim hv.1
  have h₂ := (hn x).2.1 hv.2
  have := hr.2
  omega

lemma left_tendsto {f : Time → ℝ} (hf : IsCadlag f) (t : Time) :
    Tendsto f (𝓝[<] t) (𝓝 (leftLim f t)) :=
  tendsto_leftLim_of_tendsto (hf.2 t)

/-- Over a window without a ring a trajectory moves by its noise. -/
lemma follow (hn : regular n) (hw : ∀ i, IsCadlag (w i)) (p : NoisePath r n w g h)
    (hut : u ≤ t) (he : e = false → u < t) (q : ∀ v ∈ window e u t, ¬ ring n x v) :
    topValue e (h x) t - h x u = topValue e (w x) t - w x u := by
  cases e
  · have lt := he rfl
    have := nhdsLT_neBot_of_exists_lt ⟨u, lt⟩
    refine tendsto_nhds_unique ((left_tendsto (p x).2.1 t).sub_const (h x u))
      (((left_tendsto (hw x) t).sub_const (w x u)).congr' ?_)
    filter_upwards [Ioo_mem_nhdsLT lt] with s hs
    exact ((p x).2.2.1 u s hs.1.le (quiet_count hn hs.1.le fun v hv =>
      q v ⟨hv.1, hv.2.trans_lt hs.2⟩)).symm
  · exact (p x).2.2.1 u t hut (quiet_count hn hut q)

/-- Every trajectory agrees with the tree started from its own heights at the cut. -/
theorem NoiseValue.agrees (hv : NoiseValue r n w a (fun i => h i a) e t x y) (hn : regular n)
    (hw : ∀ i, IsCadlag (w i)) (p : NoisePath r n w g h) (hat : a ≤ t) (he : e = false → a < t) :
    y = topValue e (h x) t := by
  induction hv with
  | stop no => linarith [follow hn hw p hat he no]
  | @step e t x u hu hr hl v child ih =>
    have f := follow hn hw p (window_bounds hu).2 (open_lt hu) (after_last hu hl)
    have hc : ∀ c : ℤ, c = -1 ∨ c = 0 ∨ c = 1 → v c = leftLim (h (x + c)) u := fun c hc =>
      ih c hc (window_bounds hu).1.le fun _ => (window_bounds hu).1
    have up := (p x).2.2.2 u hr.1 hr.2
    rw [hc 0 (by simp), hc (-1) (by simp), hc 1 (by simp), add_zero, ← sub_eq_add_neg, ← up]
    linarith

/-- The tree gives the largest reward over the backward paths, which are finitely many. -/
theorem NoiseValue.greatest (hv : NoiseValue r n w a g e t x y) :
    {p : List ℤ × ℤ × ℝ | NoiseRoute r n w a e t x p.1 p.2.1 p.2.2}.Finite ∧
      IsGreatest ((fun p => g p.2.1 + p.2.2) ''
        {p : List ℤ × ℤ × ℝ | NoiseRoute r n w a e t x p.1 p.2.1 p.2.2}) y := by
  induction hv with
  | @stop e t x no =>
    have route {cs z q} (hp : NoiseRoute r n w a e t x cs z q) :
        cs = [] ∧ z = x ∧ q = topValue e (w x) t - w x a := by
      cases hp with
      | stop _ => exact ⟨rfl, rfl, rfl⟩
      | step hu hr _ _ _ => exact (no _ hu hr).elim
    have eq : {p : List ℤ × ℤ × ℝ | NoiseRoute r n w a e t x p.1 p.2.1 p.2.2} =
        {([], x, topValue e (w x) t - w x a)} := by
      ext ⟨cs, z, q⟩
      constructor
      · intro hp
        obtain ⟨h₁, h₂, h₃⟩ := route hp
        exact Prod.ext h₁ (Prod.ext h₂ h₃)
      · intro hp
        obtain ⟨h₁, h₂, h₃⟩ : cs = [] ∧ z = x ∧ q = topValue e (w x) t - w x a := by
          simpa using hp
        change NoiseRoute r n w a e t x cs z q
        rw [h₁, h₂, h₃]
        exact .stop no
    rw [eq, image_singleton]
    exact ⟨finite_singleton _, isGreatest_singleton⟩
  | @step e t x u hu hr hl v child ih =>
    have route {cs z q} (hp : NoiseRoute r n w a e t x cs z q) :
        ∃ c cs' q', (c = -1 ∨ c = 0 ∨ c = 1) ∧ NoiseRoute r n w a false u (x + c) cs' z q' ∧
          cs = c :: cs' ∧ q = topValue e (w x) t - w x u + (if c = 0 then r else 0) + q' := by
      cases hp with
      | stop no => exact (no _ hu hr).elim
      | @step _ _ _ u' c cs' _ q' hu' hr' hl' hc tail =>
        obtain rfl := (hl _ hu' hr').antisymm (hl' _ hu hr)
        exact ⟨c, cs', q', hc, tail, rfl, rfl⟩
    refine ⟨?_, ?_, ?_⟩
    · let F (c : ℤ) (p : List ℤ × ℤ × ℝ) : List ℤ × ℤ × ℝ :=
        (c :: p.1, p.2.1, topValue e (w x) t - w x u + (if c = 0 then r else 0) + p.2.2)
      refine ((((ih (-1) (by simp)).1.image (F (-1))).union ((ih 0 (by simp)).1.image (F 0))).union
        ((ih 1 (by simp)).1.image (F 1))).subset ?_
      rintro ⟨cs, z, q⟩ hp
      obtain ⟨c, cs', q', rfl | rfl | rfl, tail, rfl, rfl⟩ := route hp
      · exact .inl (.inl ⟨(cs', z, q'), tail, rfl⟩)
      · exact .inl (.inr ⟨(cs', z, q'), tail, rfl⟩)
      · exact .inr ⟨(cs', z, q'), tail, rfl⟩
    · have pick : ∃ c : ℤ, (c = -1 ∨ c = 0 ∨ c = 1) ∧
          max (v 0 + r) (max (v (-1)) (v 1)) = v c + (if c = 0 then r else 0) := by
        rcases max_choice (v 0 + r) (max (v (-1)) (v 1)) with m | m
        · exact ⟨0, by simp, by simp [m]⟩
        · rcases max_choice (v (-1)) (v 1) with m' | m'
          · exact ⟨-1, by simp, by rw [m, m']; simp⟩
          · exact ⟨1, by simp, by rw [m, m']; simp⟩
      obtain ⟨c, hc, m⟩ := pick
      obtain ⟨⟨cs, z, q⟩, tail, he⟩ := (ih c hc).2.1
      refine ⟨(c :: cs, z, _), NoiseRoute.step hu hr hl hc tail, ?_⟩
      dsimp only at he ⊢
      rw [m, ← he]
      ring
    · rintro _ ⟨⟨cs, z, q⟩, hp, rfl⟩
      obtain ⟨c, cs', q', hc, tail, rfl, rfl⟩ := route hp
      have b : g z + q' ≤ v c := (ih c hc).2.2 ⟨(cs', z, q'), tail, rfl⟩
      have m : v c + (if c = 0 then r else 0) ≤ max (v 0 + r) (max (v (-1)) (v 1)) := by
        rcases hc with rfl | rfl | rfl <;> simp
      dsimp only
      linarith

end TetrominoDeposition.Mix
