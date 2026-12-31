/-
Le Chen. T:sh-order: the first common ring lies in one slice of the time
interval, and one extra ring there is paid once for the whole interval. Book, Chapter 20. The
proof follows Cell.gridGain, with one extra ring and move reward one.
-/
module
public import TetrominoDeposition.Sh.RingMass
public import TetrominoDeposition.Cell.GridGainClosure

@[expose] public section
noncomputable section
set_option autoImplicit false

open Function Set MeasureTheory ProbabilityTheory

namespace TetrominoDeposition.Sh.RingTurn

open Graphical Cell Cell.Competition

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Bits} {n : Counts} {α : unitInterval}
  {d : ℤ} {L : ℕ} [NeZero L] {s t T : Time} {r m : ℕ} {y : ℤ} {v b : ℝ}

def nearJoin (y : ℤ) (v : ℝ) (r : ℕ) (H : List Letter) : Prop :=
  ∃ A z D, H = A ++ z::D ∧ joins y v A z D ∧ |z.1| ≤ r

def ringSlice (d : ℤ) (L : ℕ) [NeZero L] (y : ℤ) (v : ℝ) (r m : ℕ) (T : Time)
    (n : Counts) (B : Bits) (i : ℕ) : Prop :=
  let R := sliceWord d L n B
  let f := sliceEnd T
  shortJoin y v r m (R (f (i+1)) T) (R (f i) (f (i+1))) (R 0 (f i))

lemma ring_bin (hn : regular n) (B : Bits) (d : ℤ) (L : ℕ) [NeZero L]
    (hst : s ≤ t) (htT : t ≤ T)
    (h : shortJoin y v r m (sliceWord d L n B t T)
      (sliceWord d L n B s t) (sliceWord d L n B 0 s)) :
    ∃ A z D, keepOrdinary (supplied d L n B T) = A ++ z::D ∧
      joins y v A z D ∧ runSize d L n B s ≤ D.length ∧ D.length < runSize d L n B t := by
  obtain ⟨A,z,D,he,hg,_⟩ := h
  refine ⟨_,z,_,?_,hg,?_,?_⟩
  · rw [slice_append hn B d L hst htT,keep_add,keep_add,he]
    simp
  · rw [List.length_append]
    exact Nat.le_add_left _ _
  · rw [runSize_extend hn B d L hst,he,List.length_append,List.length_append,
      List.length_cons]
    unfold runSize
    omega

lemma ringSlice.unique {a c : ℕ} (hT : 2 ≤ T) (hn : regular n) {B : Bits}
    (ha : a < ⌈(T:ℝ)⌉₊) (hc : c < ⌈(T:ℝ)⌉₊)
    (ga : ringSlice d L y v r m T n B a) (gc : ringSlice d L y v r m T n B c) : a = c := by
  obtain ⟨sa,ta,_⟩ := slice_bounds hT ha
  obtain ⟨sc,tc,_⟩ := slice_bounds hT hc
  obtain ⟨A,z,D,he,hg,hl,hr⟩ := ring_bin hn B d L sa ta ga
  obtain ⟨A',z',D',he',hg',hl',hr'⟩ := ring_bin hn B d L sc tc gc
  obtain ⟨_,_,rfl⟩ := hg.unique hg' (he.symm.trans he')
  exact bin_unique ((runSize_sorted hn B d L).comp (slice_sorted T)) hl hr hl' hr'

lemma find_ring (hT : 2 ≤ T) (hn : regular n) (B : Bits) (hw : smallWindows n T r m)
    (hg : nearJoin y v r (keepOrdinary (supplied d L n B T))) :
    ∃ i : Fin ⌈(T:ℝ)⌉₊, ringSlice d L y v r m T n B i := by
  obtain ⟨A,z,D,h,hg,hz⟩ := hg
  let K := runSize d L n B ∘ sliceEnd T
  have h₀ : K 0 = 0 := by simp [K,slice_zero,runSize_zero]
  have h₁ : D.length < K ⌈(T:ℝ)⌉₊ := by
    simp only [K,comp_apply,slice_last hT,runSize,sliceWord,split_at_zero hn]
    change D.length < (keepOrdinary (supplied d L n B T)).length
    rw [h,List.length_append,List.length_cons]
    omega
  obtain ⟨i,hi,hl,hr⟩ := bin_exists h₀ h₁
  obtain ⟨hs,ht,_⟩ := slice_bounds hT hi
  have H := h
  rw [slice_append hn B d L hs ht,keep_add,keep_add] at H
  rw [show K (i+1) = runSize d L n B (sliceEnd T (i+1)) from rfl,
    runSize_extend hn B d L hs] at hr
  obtain ⟨F,G,hx,rfl,rfl⟩ := window_focus H hl hr
  have hc := (hw i hi z.1 hz).component (site_bound hn B d L hs)
  exact ⟨⟨i,hi⟩,F,z,G,hx,hg,hz,hc⟩

def paySlice (d : ℤ) (L : ℕ) [NeZero L] (y : ℤ) (v b : ℝ) (r m : ℕ) (T : Time)
    (N : Ω → Counts) (B : Ω → Bits) (i : Fin ⌈(T:ℝ)⌉₊) : Set Ω :=
  {ω | priceWindow y v b (keepOrdinary (supplied d L (N ω) (B ω) T)) ∧
    ringSlice d L y v r m T (N ω) (B ω) i}

lemma pay_slice (g : MarkedClocks α P N B) (hT : 2 ≤ T) (d : ℤ) (L : ℕ) [NeZero L]
    (hy : 1 ≤ y) (hv : 0 ≤ v) (b : ℝ) (r m : ℕ)
    (hd : d + 1 + r ≤ 0) (hd' : (r:ℤ) + 2 ≤ d+L) (i : Fin ⌈(T:ℝ)⌉₊) :
    let F := paySlice d L y v b r m T N B i
    let G := {ω | halfGain d L y v b (supplied d L (N ω) (B ω) T)}
    oneShare α (sliceWidth T) m * P.real F ≤ P.real (F ∩ G) := by
  intro F G
  let s := sliceEnd T i
  let t := sliceEnd T (i.val+1)
  let R := fun a b ω => sliceWord d L (N ω) (B ω) a b
  let X := fun ω => R t T ω ++ R s t ω ++ R 0 s ω
  have he : ∀ᵐ ω ∂P, supplied d L (N ω) (B ω) T = X ω := by
    obtain ⟨hs,ht,_⟩ := slice_bounds hT i.isLt
    exact (regular_ae g.1).mono fun ω hω => slice_append hω _ _ _ hs ht
  let E := {ω | priceWindow y v b (keepOrdinary (X ω)) ∧
    ringSlice d L y v r m T (N ω) (B ω) i}
  let H := {ω | halfGain d L y v b (X ω)}
  have e : F =ᵐ[P] E := by
    filter_upwards [he] with ω hω
    simp only [F,paySlice,E,Set.mem_ofPred_eq,hω]
  have f : G =ᵐ[P] H := by
    filter_upwards [he] with ω hω
    simp only [G,H,Set.mem_ofPred_eq,hω]
  obtain ⟨hs,ht,h⟩ := slice_bounds hT i.isLt
  rw [measureReal_congr e,measureReal_congr (e.inter f),← h]
  exact window_gain g hs ht d L hy hv b r m hd hd'

/-- One extra ring is paid once for the whole interval. -/
theorem ring_grid (g : MarkedClocks α P N B) (hT : 2 ≤ T) (d : ℤ) (L : ℕ) [NeZero L]
    (hy : 1 ≤ y) (hv : 0 ≤ v) (b : ℝ) (r m : ℕ)
    (hd : d + 1 + r ≤ 0) (hd' : (r:ℤ) + 2 ≤ d+L) :
    let X := fun ω => supplied d L (N ω) (B ω) T
    oneShare α (sliceWidth T) m * P.real {ω | priceWindow y v b (keepOrdinary (X ω)) ∧
        nearJoin y v r (keepOrdinary (X ω)) ∧ smallWindows (N ω) T r m} ≤
      P.real {ω | halfGain d L y v b (X ω)} := by
  intro X
  have hp := supplied_event g d L T (fun w => priceWindow y v b (keepOrdinary w))
  have hg := supplied_event g d L T (halfGain d L y v b)
  obtain ⟨C,hc,ha,hr⟩ := regular_subset g.1
  refine sum_slices (F := paySlice d L y v b r m T N B) hc ha hg ?_ ?_ ?_ (share_nonneg _ _ _)
    (pay_slice g hT d L hy hv b r m hd hd')
  · intro i
    obtain ⟨hs,ht,_⟩ := slice_bounds hT i.isLt
    exact hp.inter (read_three g d L hs ht (shortJoin y v r m))
  · rintro ω ⟨⟨hp,hn,hw⟩,hω⟩
    obtain ⟨i,hi⟩ := find_ring hT (hr ω hω) (B ω) hw hn
    exact Set.mem_iUnion.mpr ⟨i,hp,hi⟩
  · intro i j ω hω hi hj
    exact Fin.ext (ringSlice.unique hT (hr ω hω) i.isLt j.isLt hi.2 hj.2)

end TetrominoDeposition.Sh.RingTurn
