/-
Le Chen. Proof of L:exit-band, fifth part: the height after a short time
with one ring, when the neighbours do not ring and the three noises stay close. Book, Chapter
12.
-/
module

public import TetrominoDeposition.Mix.NoiseExists

@[expose] public section
noncomputable section

open Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Mix

open Graphical (Counts Time Profile regular ring)

variable {n : Counts} {w : Noise} {f : Profile ℝ} {h : ℤ → Time → ℝ} {r ε : ℝ} {s t u : Time}
  {x : ℤ}

/-- The height a ring gives, read at the time s. -/
def ringValue (r : ℝ) (h : ℤ → Time → ℝ) (x : ℤ) (s : Time) : ℝ :=
  max (h x s + r) (max (h (x - 1) s) (h (x + 1) s))

/-- Without a ring just before u, the left limit is close to the value at s. -/
lemma left_height (p : NoisePath r n w f h) (hsu : s < u) (hut : u ≤ t)
    (q : ∀ v ∈ Ico s u, n x s = n x v) (hc : ∀ v ∈ Icc s t, |w x t - w x v| ≤ ε) :
    |leftLim (h x) u - h x s| ≤ 2 * ε := by
  have : (𝓝[<] u).NeBot := nhdsLT_neBot_of_exists_lt ⟨s, hsu⟩
  have h1 : Tendsto (fun v => h x v - h x s) (𝓝[<] u) (𝓝 (leftLim (h x) u - h x s)) :=
    (left_tendsto (p x).2.1 u).sub_const _
  refine le_of_tendsto h1.abs ?_
  filter_upwards [Ioo_mem_nhdsLT hsu] with v hv
  rw [(p x).2.2.1 s v hv.1.le (q v ⟨hv.1.le, hv.2⟩)]
  have h2 := hc v ⟨hv.1.le, hv.2.le.trans hut⟩
  have h3 := hc s ⟨le_rfl, hsu.le.trans hut⟩
  rw [abs_le] at *
  constructor <;> linarith [h2.1, h2.2, h3.1, h3.2]

theorem one_ring (hn : regular n) (p : NoisePath r n w f h) (hst : s ≤ t)
    (h1 : n x t = n x s + 1) (hl : n (x-1) t = n (x-1) s)
    (hr : n (x+1) t = n (x+1) s)
    (c0 : ∀ v ∈ Icc s t, |w x t - w x v| ≤ ε) (cl : ∀ v ∈ Icc s t, |w (x-1) t - w (x-1) v| ≤ ε)
    (cr : ∀ v ∈ Icc s t, |w (x+1) t - w (x+1) v| ≤ ε) :
    |h x t - (ringValue r h x s + (w x t - w x s))| ≤ 4 * ε := by
  have hm (y : ℤ) : Monotone (n y) := (hn y).2.1
  obtain ⟨u, hu, hring⟩ : ∃ u ∈ Ioc s t, ring n x u := by
    by_contra hno
    push Not at hno
    have := quiet_count hn hst hno
    omega
  have hjump := ((hn x).2.2.2.2 u hring).1
  -- the counts around the ring
  have before : ∀ v ∈ Ico s u, n x s = n x v := fun v hv => by
    have a1 := hm x hv.1
    have a2 := (hm x).le_leftLim hv.2
    have a3 := hm x hu.2
    omega
  have after : n x u = n x t := by
    have a1 := (hm x).le_leftLim hu.1
    have a3 := hm x hu.2
    omega
  have still (y : ℤ) (hy : n y t = n y s) : ∀ v ∈ Ico s u, n y s = n y v := fun v hv => by
    have a1 := hm y hv.1
    have a2 := hm y (hv.2.le.trans hu.2)
    omega
  have e0 := left_height p hu.1 hu.2 before c0
  have el := left_height p hu.1 hu.2 (still _ hl) cl
  have er := left_height p hu.1 hu.2 (still _ hr) cr
  have top := (p x).2.2.2 u hring.1 hring.2
  have last := (p x).2.2.1 u t hu.2 after
  have hmax : |h x u - ringValue r h x s| ≤ 2 * ε := by
    rw [top, ringValue]
    refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le ?_
      ((abs_max_sub_max_le_max _ _ _ _).trans (max_le el er)))
    rwa [add_sub_add_right_eq_sub]
  have c1 := c0 u ⟨hu.1.le, hu.2⟩
  have c2 := c0 s ⟨le_rfl, hst⟩
  rw [abs_le] at *
  constructor <;> linarith [hmax.1, hmax.2, c1.1, c1.2, c2.1, c2.2]

end TetrominoDeposition.Mix
