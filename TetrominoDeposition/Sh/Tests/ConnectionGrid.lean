/-
Le Chen. Chapter 20. A single local test on all pairs and both endpoint layers.
Adapted from Cell.PowerConnection Search, Test, Window and Grid.
-/
module

public import TetrominoDeposition.Sh.Tests.ConnectionOffer

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Sh.AnchorTest

open Graphical
open Cell (Window initialWindow moveWindow)

universe u

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts}

open Shells Anchor CuttingPlanarity
open scoped Classical

namespace Connection

open Cell Cell.Competition Cell.PowerConnection Cell.SpatialTest

variable {A : Tag → Set Time} {a b : Time} {x y : ℤ} {k : ℕ} {u : ℝ} {n : Counts}
  {S : Scale 1} {s₀ : Time} {i : ℤ} {C : ℝ}

def miss (A : Tag → Set Time) (a b : Time) (x y : ℤ) (k : ℕ) (u : ℝ) : Set ClockField :=
  {f | let l := boxLetters a b (around y k) (region A f)
       deep k y l ∨ l.foldr paidRow (startPay k x u) y < u}

lemma miss_local : IsLocal A (miss A a b x y k u) :=
  words_local A a b (around y k) a b (around y k)
    (fun l _ => deep k y l ∨ l.foldr paidRow (startPay k x u) y < u)

lemma miss_iff (hn : good n) (hab : a ≤ b) (hw : readsWindow A a b y k) :
    fieldOf n full ∈ miss A a b x y k u ↔ chain n a k y (Ioc a b) ∨ ¬ earns n a b x y u := by
  obtain ⟨l,hl,_⟩ := schedule_exists hn.1 a b (around y k)
  simp only [miss,mem_ofPred_eq,word_read hn.1 full hab hw hl]
  rw [← depth_word hn.1 full hl (i := y) (k := k) (fun _ h => h)]
  by_cases hd : chain n a k y (Ioc a b)
  · simp only [hd,true_or]
  rw [← paid_word hn hab hl (fun _ h => h) hd,or_iff_right hd,or_iff_right hd]
  have hm := (((pathMaxima 1 ⟨zero_le_one,le_rfl⟩).2 n hn full).2 a b hab y).2.2.2 (startPay k x u)
  rw [← not_le]
  apply not_congr
  constructor
  · intro h
    obtain ⟨z,v,cs,hr,he⟩ := hm.1
    obtain ⟨p,hp,hy,hz,_,hv⟩ := (moves_iff hn hab).mp hr
    have hi : u ≤ startPay k x u z + v := h.trans_eq he
    have hz' : z = x := by
      by_contra hne
      rw [startPay,ite_eq_right hne] at hi
      linarith only [hi,hv,short_history hn hab hp hy hd]
    exact ⟨p,hp,hy,hz.trans hz',by simpa [startPay,hv,hz'] using hi⟩
  · rintro ⟨p,hp,hy,hx,hu⟩
    have h : moves 1 n full a y (Ioc a b) p.word x (pay p) := (moves_iff hn hab).mpr
      ⟨p,hp,hy,hx,rfl,rfl⟩
    exact hu.trans (hm.2 ⟨x,_,_,h,by simp [startPay]⟩)

def single (S : Scale 1) (s₀ : Time) (i : ℤ) (C : ℝ) (p : Index) : Set ClockField :=
  let a := atIndex s₀ p.1.1
  let b := atIndex s₀ p.2.1
  miss (slabBox S s₀ i C) a b p.1.2 p.2.2 (limit S.L) (price S a b)

def bad (S : Scale 1) (s₀ : Time) (i : ℤ) (C : ℝ) : Set ClockField :=
  ⋃ p ∈ queries S s₀ i, single S s₀ i C p

lemma local_bad : IsLocal (slabBox S s₀ i C) (bad S s₀ i C) := by
  rw [bad, ← Set.iUnion_subtype (fun p => p ∈ queries S s₀ i)
    (fun p => single S s₀ i C p.val)]
  exact IsLocal.iUnion fun _ => miss_local

/-- The grid uses physical inputs first, while the path convention
starts at the later, output site. Round strictly inside at the later end. -/
lemma outside (hn : good n) (hC : 300 ≤ C) (h : fieldOf n full ∉ bad S s₀ i C) :
    connected n S.v s₀ S.L i S.W S.ε C := by
  intro y hy x hx A B hAB hd
  change |(x : ℝ) - i| ≤ S.W at hx
  change |(y : ℝ) - i| ≤ S.W at hy
  let s := (-time B).toNNReal
  let t := (-time A).toNNReal
  have h₁ : time B ≤ -(s₀ : ℝ) := Prod.Lex.monotone_fst _ _ hAB.2.2
  have h₂ : -((s₀ + S.L : Time) : ℝ) ≤ time A := Prod.Lex.monotone_fst _ _ hAB.2.1
  have h₃ : time A ≤ time B := Prod.Lex.monotone_fst _ _ hAB.1.2.2.1
  have hs : (s : ℝ) = -time B := Real.coe_toNNReal _ (by linarith [s₀.coe_nonneg])
  have ht : (t : ℝ) = -time A := Real.coe_toNNReal _ (by linarith [s₀.coe_nonneg])
  have hst : s₀ ≤ s := NNReal.coe_le_coe.mp (by linarith)
  have htt : t ≤ s₀ + S.L := NNReal.coe_le_coe.mp (by linarith)
  obtain ⟨m,hm,r,hr,ha,hb,hl,H⟩ := rounding (S := S) hst htt (by linarith)
  let a := atIndex s₀ m
  let b := atIndex s₀ r
  have Q : Query S s₀ i a b x y := ⟨hst.trans ha,hb.le.trans htt,H,hx,hy⟩
  have hk : ((m,x),(r,y)) ∈ queries S s₀ i := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_,?_⟩,Q⟩
    · exact Finset.mem_product.mpr ⟨hm,mem_sites (hx.trans S.narrow)⟩
    · exact Finset.mem_product.mpr ⟨hr,mem_sites (hy.trans S.narrow)⟩
  have off : fieldOf n full ∉ miss (slabBox S s₀ i C) a b x y (limit S.L) (price S a b) :=
    fun e => h (mem_biUnion hk e)
  rw [miss_iff hn H.ordered (Q.reads hC),not_or,not_not] at off
  obtain ⟨p,hp,hpy,hpx,hq⟩ := off.2
  have hv : p.Confined none (band i (C * S.L)) := by
    intro d _
    have hu := motion hn.1 (span_pre H.ordered) hp d
    rw [hpy] at hu
    change |(p.site d : ℝ) - i| ≤ C * S.L
    linarith only [hu,hy,abs_sub_le (p.site d : ℝ) y i,Query.room hC S,
      short_history hn H.ordered hp hpy off.1,
      (Nat.cast_nonneg (limit S.L) : (0 : ℝ) ≤ _)]
  have hA : A ≤ pre b := Prod.Lex.toLex_le_toLex.mpr (.inl
    (show time A < -(b : ℝ) by linarith [NNReal.coe_lt_coe.mpr hb]))
  have hB : pre a ≤ B := by
    have le : -(a : ℝ) ≤ time B := by linarith [NNReal.coe_le_coe.mpr ha]
    rcases le.eq_or_lt with e | e
    · exact Prod.Lex.toLex_le_toLex.mpr (.inr ⟨e,Fin.zero_le _⟩)
    · exact Prod.Lex.toLex_le_toLex.mpr (.inl e)
  obtain ⟨q,hq',he,hf,hv',hpay⟩ := pad hn (span_pre H.ordered) hp hv hAB.1 hA hB
  refine ⟨q,hq',he.trans hpy,hf.trans hpx,hv',le_trans ?_ (hq.trans hpay)⟩
  unfold price
  exact sub_le_sub (mul_le_mul_of_nonneg_left (by linarith) S.hv) le_rfl

end Connection

end TetrominoDeposition.Sh.AnchorTest
