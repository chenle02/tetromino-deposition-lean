/-
Le Chen. B09 pure bridge from slab records modSlab to original records: regularity and
goodness of stopped counts, ring/fires/cover agreement up to e, route transfer on common
windows, and weightsAt/penGoodRec equivalence between relative slab windows (s, t'] and
physical windows (w+s, w+t'].
-/
module

public import TetrominoDeposition.Cell.PhysicalModulusCellTest
public import TetrominoDeposition.Cell.MovedRoute
public import TetrominoDeposition.Cell.Stay

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter Topology
open scoped NNReal ENNReal

namespace TetrominoDeposition.Cell

open Graphical Endgame

namespace PhysicalModulus

lemma leftLim_eq_of_upto {f g : Time → ℕ} {a : Time} (h : ∀ t, t ≤ a → f t = g t) :
    Function.leftLim f a = Function.leftLim g a := by
  have hae : f =ᶠ[𝓝[<] a] g :=
    Filter.eventually_of_mem self_mem_nhdsWithin (fun t ht => h t (le_of_lt ht))
  have hmap : Filter.map f (𝓝[<] a) = Filter.map g (𝓝[<] a) := Filter.map_congr hae
  have hfa : f a = g a := h a le_rfl
  have htiff : (∃ y, Filter.Tendsto f (𝓝[<] a) (𝓝 y)) ↔
      (∃ y, Filter.Tendsto g (𝓝[<] a) (𝓝 y)) := by
    constructor
    · rintro ⟨y, hy⟩
      refine ⟨y, ?_⟩
      rw [Filter.Tendsto] at hy ⊢
      rw [hmap] at hy
      exact hy
    · rintro ⟨y, hy⟩
      refine ⟨y, ?_⟩
      rw [Filter.Tendsto] at hy ⊢
      rw [← hmap] at hy
      exact hy
  by_cases hbot : 𝓝[<] a = ⊥
  · rw [leftLim_eq_of_eq_bot f hbot, leftLim_eq_of_eq_bot g hbot]
    exact hfa
  · have hne : NeBot (𝓝[<] a) := ⟨hbot⟩
    by_cases hex : ∃ y, Filter.Tendsto f (𝓝[<] a) (𝓝 y)
    · obtain ⟨y, hy⟩ := hex
      have hyg : Filter.Tendsto g (𝓝[<] a) (𝓝 y) := by
        rw [Filter.Tendsto]
        rw [← hmap]
        exact hy
      rw [leftLim_eq_of_tendsto hy, leftLim_eq_of_tendsto hyg]
    · have hexg : ¬ ∃ y, Filter.Tendsto g (𝓝[<] a) (𝓝 y) :=
        fun hh => hex (htiff.mpr hh)
      rw [leftLim_eq_of_not_tendsto f hex, leftLim_eq_of_not_tendsto g hexg]
      exact hfa

lemma stopped_leftLim (n : Counts) (b : Marks) (e t : Time) (i : ℤ) (ht : t ≤ e) :
    Function.leftLim ((stopped n b e).1 i) t = Function.leftLim (n i) t := by
  apply leftLim_eq_of_upto
  intro u hu
  show n i (min u e) = n i u
  rw [min_eq_left (le_trans hu ht)]

lemma stopped_ring_iff (n : Counts) (b : Marks) (e t : Time) (i : ℤ) (ht : t ≤ e) :
    ring (stopped n b e).1 i t ↔ ring n i t := by
  unfold ring
  have h1 : (stopped n b e).1 i t = n i t := by
    show n i (min t e) = n i t
    rw [min_eq_left ht]
  rw [h1, stopped_leftLim n b e t i ht]

lemma stopped_ring_le (n : Counts) (b : Marks) (e t : Time) (i : ℤ)
    (hr : ring (stopped n b e).1 i t) : t ≤ e := by
  by_contra hnot
  have het : e < t := lt_of_not_ge hnot
  have h1 : (stopped n b e).1 i t = n i e := by
    show n i (min t e) = n i e
    rw [min_eq_right (le_of_lt het)]
  have hll : Function.leftLim ((stopped n b e).1 i) t = n i e := by
    have : NeBot (𝓝[<] t) := nhdsLT_neBot_of_exists_lt ⟨e, het⟩
    apply leftLim_eq_of_tendsto
    refine Filter.Tendsto.congr' (f₁ := fun _ : Time => n i e) ?_ tendsto_const_nhds
    filter_upwards [Filter.eventually_of_mem (mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds het))
      (fun r hr => show e < r from hr)] with r hr
    show n i e = n i (min r e)
    rw [min_eq_right (le_of_lt hr)]
  have hlt := hr.2
  rw [h1, hll] at hlt
  exact (lt_irrefl _ hlt)

lemma regular_stopped (hn : regular n) (b : Marks) (e : Time) :
    regular (stopped n b e).1 := by
  intro i
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · show n i (min (0 : Time) e) = 0
    rw [min_eq_left (show (0 : Time) ≤ e from bot_le)]
    exact (hn i).1
  · intro r s hrs
    show n i (min r e) ≤ n i (min s e)
    exact (hn i).2.1 (min_le_min hrs le_rfl)
  · refine ⟨?_, ?_⟩
    · intro x
      change Filter.Tendsto ((stopped n b e).1 i) (𝓝[>] x) (𝓝 (n i (min x e)))
      by_cases hx : x < e
      · have hbase : Filter.Tendsto (n i) (𝓝[>] x) (𝓝 (n i x)) :=
          (hn i).2.2.1.isRightContinuous x
        have hmx : n i (min x e) = n i x := by rw [min_eq_left (le_of_lt hx)]
        rw [hmx]
        refine Filter.Tendsto.congr' ?_ hbase
        filter_upwards [self_mem_nhdsWithin,
          Filter.eventually_of_mem (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hx))
            (fun r hr => show r < e from hr)] with r _hr1 hr2
        show n i r = n i (min r e)
        rw [min_eq_left (le_of_lt hr2)]
      · have hmx : min x e = e := min_eq_right (not_lt.mp hx)
        rw [hmx]
        refine Filter.Tendsto.congr' (f₁ := fun _ : Time => n i e) ?_ tendsto_const_nhds
        filter_upwards [self_mem_nhdsWithin] with r hr
        show n i e = n i (min r e)
        have hr' : x < r := hr
        have her : e < r := lt_of_le_of_lt (not_lt.mp hx) hr'
        rw [min_eq_right (le_of_lt her)]
    · intro x
      by_cases hxe : x ≤ e
      · obtain ⟨l, hl⟩ := (hn i).2.2.1.tendsto_nhdsLT x
        refine ⟨l, Filter.Tendsto.congr' ?_ hl⟩
        filter_upwards [self_mem_nhdsWithin] with r hr
        have hrle : r ≤ e := le_trans (le_of_lt (show r < x from hr)) hxe
        show n i r = n i (min r e)
        rw [min_eq_left hrle]
      · have hex : e < x := not_le.mp hxe
        refine ⟨n i e, Filter.Tendsto.congr' (f₁ := fun _ : Time => n i e) ?_ tendsto_const_nhds⟩
        filter_upwards [Filter.eventually_of_mem (mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hex))
          (fun r hr => show e < r from hr)] with r hr
        show n i e = n i (min r e)
        rw [min_eq_right (le_of_lt hr)]
  · intro T
    have hsub : {t | t ≤ T ∧ ring (stopped n b e).1 i t} ⊆
        {t | t ≤ min T e ∧ ring n i t} := by
      intro t ht
      have hte := stopped_ring_le n b e t i ht.2
      exact ⟨le_min ht.1 hte, (stopped_ring_iff n b e t i hte).mp ht.2⟩
    exact ((hn i).2.2.2.1 (min T e)).subset hsub
  · intro t hr
    have hte := stopped_ring_le n b e t i hr
    have hrn : ring n i t := (stopped_ring_iff n b e t i hte).mp hr
    obtain ⟨hj1, hj2⟩ := (hn i).2.2.2.2 t hrn
    constructor
    · have h1 : (stopped n b e).1 i t = n i t := by
        show n i (min t e) = n i t
        rw [min_eq_left hte]
      rw [h1, stopped_leftLim n b e t i hte]
      exact hj1
    · intro a' ha'
      have h1 : (stopped n b e).1 a' t = n a' t := by
        show n a' (min t e) = n a' t
        rw [min_eq_left hte]
      rw [h1, stopped_leftLim n b e t a' hte]
      exact hj2 a' ha'

lemma chain_of_ring_imp {n₁ n₂ : Counts} {s : Time} {k : ℕ} {x : ℤ} {w : Set Time}
    (hring : ∀ i u, ring n₁ i u → ring n₂ i u) :
    chain n₁ s k x w → chain n₂ s k x w := by
  induction k generalizing x w with
  | zero => intro _; trivial
  | succ k ih =>
    rintro ⟨u, hu, j, hj, hr, c, hc, tail⟩
    exact ⟨u, hu, j, hj, hring (x - j) u hr, c, hc, ih tail⟩

lemma good_stopped {n : Counts} (hn : good n) (b : Marks) (e : Time) :
    good (stopped n b e).1 := by
  refine ⟨regular_stopped hn.1 b e, ?_⟩
  intro s t hst x
  obtain ⟨k, hk⟩ := hn.2 s t hst x
  refine ⟨k, fun hch => hk ?_⟩
  exact chain_of_ring_imp
    (fun i u hr => (stopped_ring_iff n b e u i (stopped_ring_le n b e u i hr)).mp hr) hch

lemma good_modSlab {n : Counts} (hn : good n) (b : Marks) (w e : Time) :
    good (modSlab n b w e).1 :=
  elapsed_good (good_stopped hn b e) w

lemma fires_stopped_of_le {n : Counts} (hn : regular n) (b : Marks) {e t : Time}
    (hte : t ≤ e) (a : ℤ) (g : Mark) :
    fires (stopped n b e).1 (stopped n b e).2 a t g ↔ fires n b a t g := by
  unfold fires
  by_cases hr : ring n a t
  · have hll : Function.leftLim ((stopped n b e).1 a) t = Function.leftLim (n a) t :=
      stopped_leftLim n b e t a hte
    have hle : n a t ≤ n a e := (hn a).2.1 hte
    have hidx : Function.leftLim (n a) t < n a e := lt_of_lt_of_le hr.2 hle
    have hmark : (stopped n b e).2 (a, Function.leftLim ((stopped n b e).1 a) t) =
        b (a, Function.leftLim (n a) t) := by
      show (if Function.leftLim ((stopped n b e).1 a) t < n a e
        then b (a, Function.leftLim ((stopped n b e).1 a) t) else (19, false)) =
        b (a, Function.leftLim (n a) t)
      rw [hll, ite_eq_left hidx]
    exact ⟨fun h => ⟨(stopped_ring_iff n b e t a hte).mp h.1, by rw [← hmark]; exact h.2⟩,
      fun h => ⟨(stopped_ring_iff n b e t a hte).mpr h.1, by rw [hmark]; exact h.2⟩⟩
  · exact ⟨fun h => absurd (h.1) (fun hs => hr ((stopped_ring_iff n b e t a hte).mp hs)),
      fun h => absurd h.1 hr⟩

lemma cover_stopped_of_le {n : Counts} (hn : regular n) (b : Marks) {e t : Time}
    (hte : t ≤ e) (x : ℤ) :
    cover (stopped n b e).1 (stopped n b e).2 x t ↔ cover n b x t := by
  unfold cover
  simp only [fires_stopped_of_le hn b hte]

lemma route_congr_of_fires_le {n₁ n₂ : Counts} {b₁ b₂ : Marks} {s : Time} {e : Time}
    (hf : ∀ t : Time, 0 < t → t ≤ e → ∀ a g,
      fires n₁ b₁ a t g ↔ fires n₂ b₂ a t g)
    (hc : ∀ t : Time, 0 < t → t ≤ e → ∀ x,
      cover n₁ b₁ x t ↔ cover n₂ b₂ x t)
    {w : Set Time} {y : ℤ} {cs : List ℤ} {x q : ℤ}
    (h : Route n₁ b₁ s y w cs x q) (hwl : w ⊆ Ioi s) (hwu : ∀ u ∈ w, u ≤ e) :
    Route n₂ b₂ s y w cs x q := by
  induction h with
  | @stop xs w no =>
      apply Route.stop
      intro v hv
      have hv0 : 0 < v := lt_of_le_of_lt bot_le (hwl hv)
      intro hcv
      exact no v hv ((hc v hv0 (hwu v hv) xs).mpr hcv)
  | @step y w u i g c rest x q hu fire hit last read tail ih =>
      have hu0 : 0 < u := lt_of_le_of_lt bot_le (hwl hu)
      have hue : u ≤ e := hwu u hu
      have hwl' : Ioo s u ⊆ Ioi s := fun v hv => hv.1
      have hwu' : ∀ v ∈ Ioo s u, v ≤ e := fun v hv => le_trans (le_of_lt hv.2) hue
      refine .step hu ((hf u hu0 hue i g).mp fire) hit ?_ read (ih hwl' hwu')
      intro v hv hcv
      have hv0 : 0 < v := lt_of_le_of_lt bot_le (hwl hv)
      exact last v hv ((hc v hv0 (hwu v hv) y).mpr hcv)

lemma route_congr_of_fires_le_iff {n₁ n₂ : Counts} {b₁ b₂ : Marks} {s : Time} {e : Time}
    (hf : ∀ t : Time, 0 < t → t ≤ e → ∀ a g,
      fires n₁ b₁ a t g ↔ fires n₂ b₂ a t g)
    (hc : ∀ t : Time, 0 < t → t ≤ e → ∀ x,
      cover n₁ b₁ x t ↔ cover n₂ b₂ x t)
    {w : Set Time} {y : ℤ} {cs : List ℤ} {x q : ℤ}
    (hwl : w ⊆ Ioi s) (hwu : ∀ u ∈ w, u ≤ e) :
    Route n₁ b₁ s y w cs x q ↔ Route n₂ b₂ s y w cs x q :=
  ⟨fun h => route_congr_of_fires_le hf hc h hwl hwu,
   fun h => route_congr_of_fires_le
     (fun t h0 ht a g => (hf t h0 ht a g).symm)
     (fun t h0 ht x => (hc t h0 ht x).symm) h hwl hwu⟩

lemma route_stopped_iff {n : Counts} (hn : regular n) (b : Marks) (e : Time)
    {s : Time} {y : ℤ} {cs : List ℤ} {x q : ℤ} {w : Set Time}
    (hwl : w ⊆ Ioi s) (hwu : ∀ u ∈ w, u ≤ e) :
    Route (stopped n b e).1 (stopped n b e).2 s y w cs x q ↔
      Route n b s y w cs x q :=
  route_congr_of_fires_le_iff
    (fun _t _ hte a g => fires_stopped_of_le hn b hte a g)
    (fun _t _ hte x => cover_stopped_of_le hn b hte x) hwl hwu

lemma route_modSlab_iff {n : Counts} (hn : good n) (b : Marks) (w D s t : Time)
    (htD : t ≤ D) {y : ℤ} {cs : List ℤ} {x q : ℤ} :
    Route (modSlab n b w (w + D)).1 (modSlab n b w (w + D)).2 s y (Ioc s t) cs x q ↔
      Route n b (w + s) y (Ioc (w + s) (w + t)) cs x q := by
  have hreg : regular (stopped n b (w + D)).1 := regular_stopped hn.1 b (w + D)
  have hwu_phys : ∀ u ∈ Ioc (w + s) (w + t), u ≤ w + D := by
    intro u hu
    exact le_trans hu.2 (add_le_add le_rfl htD)
  have hwl_phys : (Ioc (w + s) (w + t) : Set Time) ⊆ Ioi (w + s) := fun u hu => hu.1
  constructor
  · intro h
    have h1 : Route (stopped n b (w + D)).1 (stopped n b (w + D)).2 (w + s) y
        (Ioc (w + s) (w + t)) cs x q :=
      route_restore hreg (moved_closed w s t) h
    exact (route_stopped_iff hn.1 b (w + D) hwl_phys hwu_phys).mp h1
  · intro h
    have h1 : Route (stopped n b (w + D)).1 (stopped n b (w + D)).2 (w + s) y
        (Ioc (w + s) (w + t)) cs x q :=
      (route_stopped_iff hn.1 b (w + D) hwl_phys hwu_phys).mpr h
    exact route_resume hreg (moved_closed w s t) h1

lemma weightsAt_modSlab_iff {n : Counts} (hn : good n) (b : Marks) (w D s t : Time)
    (htD : t ≤ D) (x y q : ℤ) :
    q ∈ weightsAt (modSlab n b w (w + D)).1 (modSlab n b w (w + D)).2 s t x y ↔
      q ∈ weightsAt n b (w + s) (w + t) x y := by
  unfold weightsAt
  constructor
  · rintro ⟨cs, hcs⟩
    exact ⟨cs, (route_modSlab_iff hn b w D s t htD).mp hcs⟩
  · rintro ⟨cs, hcs⟩
    exact ⟨cs, (route_modSlab_iff hn b w D s t htD).mpr hcs⟩

lemma penWinPred_modSlab_iff {n : Counts} (hn : good n) (b : Marks) (w D : Time)
    (v0 Bs pen : ℝ) (s t' : Time) (ht'D : t' ≤ D) (z_c : ℝ) :
    penWinPred (modSlab n b w (w + D)).1 (modSlab n b w (w + D)).2 v0 Bs pen s t' z_c ↔
      penWinPred n b v0 Bs pen (w + s) (w + t') z_c := by
  have hdur : (((w + t' : Time) : ℝ) - ((w + s : Time) : ℝ)) =
      ((t' : ℝ) - (s : ℝ)) := by
    simp only [NNReal.coe_add]
    ring
  unfold penWinPred
  rw [hdur]
  constructor
  · intro h x y q hy hq
    exact h x y q hy ((weightsAt_modSlab_iff hn b w D s t' ht'D x y q).mpr hq)
  · intro h x y q hy hq
    exact h x y q hy ((weightsAt_modSlab_iff hn b w D s t' ht'D x y q).mp hq)

lemma mem_penGoodRec_modSlab_iff {n : Counts} (hn : good n) (b : Marks) (w D : Time)
    (v0 Bs pen : ℝ) (s t' : Time) (_hst : s ≤ t') (ht'D : t' ≤ D) (hBs : 0 < Bs)
    (z_c : ℝ) :
    modSlab n b w (w + D) ∈ penGoodRec v0 Bs pen z_c s t' ↔
      penWinPred n b v0 Bs pen (w + s) (w + t') z_c := by
  have hgood : good (modSlab n b w (w + D)).1 := good_modSlab hn b w (w + D)
  have h1 := penGoodRec_mem_iff (n := (modSlab n b w (w + D)).1)
    (b := (modSlab n b w (w + D)).2) (v0 := v0) (Bs := Bs) (pen := pen)
    (s := s) (t' := t') (z := z_c) hgood hBs
  exact h1.trans (penWinPred_modSlab_iff hn b w D v0 Bs pen s t' ht'D z_c)

end PhysicalModulus

end TetrominoDeposition.Cell
