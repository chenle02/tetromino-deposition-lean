/-
Le Chen. Square spatial tests, D. Adapt the chain in Cell/CoverClosure to the
comparable-age bound, an exact time radius A S, Q5 secants and straight square scores.
-/
module

public import TetrominoDeposition.Sh.Tests.SpatialLevels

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

open Cell Cell.SpatialTest

lemma cover_sum {n S C₀ K C X : ℝ} (hnS : n ≤ S) (hS : 1 ≤ S) (hC₀ : 0 < C₀)
    (hK : 1 ≤ K) (hX : 0 < X) (hC : 2*C₀ + 4*K ≤ C) (hC3 : 1 + C₀ ≤ C) :
    n * (2 * (C₀ * (1+S)^C₀ * X)) + 4*K*(1+S) * X ≤ C * (1+S)^C * X := by
  have h1 : n * (1+S)^C₀ ≤ (1+S)^C := by
    calc
      _ ≤ (1+S)*(1+S)^C₀ := by gcongr; linarith
      _ = (1+S)^(1+C₀) := by rw [Real.rpow_add (by positivity),Real.rpow_one]
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by linarith) hC3
  have h2 : 1+S ≤ (1+S)^C := Real.self_le_rpow_of_one_le (by linarith) (by linarith)
  calc
    _ = (2*C₀*(n*(1+S)^C₀) + 4*K*(1+S))*X := by ring
    _ ≤ (2*C₀*(1+S)^C + 4*K*(1+S)^C)*X := by gcongr
    _ = (2*C₀ + 4*K)*(1+S)^C*X := by ring
    _ ≤ _ := by gcongr

theorem cover_at {A C₀ c₀ K d : ℝ} {V : ℝ → ℝ}
    (H : ComparisonWith.{u} A C₀ c₀) (hC₀ : 0 < C₀) (hc₀ : 0 < c₀)
    (hV : ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : Ω → Counts), Clocks P N → anchorSpeed P N = V)
    (hVe : ∀ x, V (-x) = V x)
    (hB : Bounds.{u} V K d) (hK : 1 ≤ K) (hd : 0 < d)
    {p cs om : ℝ} (hp : 1 ≤ p) (hcs : 0 < cs) (hom : 0 < om)
    (s : Time) (i : ℤ) (n : ℕ) (hn : 1 ≤ n) {b x : ℝ} (hb : 0 < b) (hb1 : b ≤ 1) (hx : 0 ≤ x)
    {u β : ℕ → ℝ} (hu : ∀ j : ℕ, 0 < u (j+1) ∧ u (j+1) < β j ∧ β j < u j ∧ u j ≤ b/2 ∧
      cs * b^p * (2:ℝ)^(-p*j) ≤ min (β j - u (j+1)) (u j - β j) *
        (secant V (β j) (u j) - secant V (u (j+1)) (β j)))
    {c C : ℝ} (hA : A = (4:ℝ)^(p/om))
    (hc : c = min (c₀*(min 1 cs)^2) (d/16)) (hC : C = C₀*A + A + 2*C₀ + 4*K + 400) :
    ∃ F : ℕ → Set ClockField,
      (∀ j, IsLocal (box s (A * scaleAt (n+x) A j).toNNReal i (C * scaleAt (n+x) A j)) (F j)) ∧
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (N : Ω → Counts), Clocks P N →
        (∀ᵐ ω ∂P, b*n + x < |free (N ω) s (i+n) - free (N ω) s i| →
          ∃ j, fieldOf (N ω) full ∈ F j) ∧
        ∀ j, P.real {ω | fieldOf (N ω) full ∈ F j} ≤ C * (1 + scaleAt (n+x) A j)^C *
          Real.exp (-(c * b^(2*p) * scaleAt (n+x) A j * A^(-((j:ℝ)*om)))) := by
  classical
  have hA1 : 1 < A := by
    rw [hA]; exact Real.one_lt_rpow (by norm_num) (div_pos (by linarith) hom)
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨Y,hYd⟩ : ∃ Y : ℝ, Y = n + x := ⟨_,rfl⟩
  have hY : 1 ≤ Y := by rw [hYd]; linarith
  obtain ⟨S,hSd⟩ : ∃ S : ℕ → ℝ, S = scaleAt (n+x) A := ⟨_,rfl⟩
  have hS : ∀ j, S j = Y * A^j := fun j => by rw [hSd, hYd]; rfl
  have hS1 : ∀ j, 1 ≤ S j := fun j => by
    rw [hS]; exact one_le_mul_of_one_le_of_one_le hY (one_le_pow₀ hA1.le)
  have hSs : ∀ j, S (j+1) = A * S j := fun j => by rw [hS, hS, pow_succ]; ring
  have hS0 : S 0 = Y := by rw [hS, pow_zero, mul_one]
  rw [← hSd]
  obtain ⟨T,hTd⟩ : ∃ T : ℕ → Time, T = fun j => (S j).toNNReal := ⟨_,rfl⟩
  have hT : ∀ j, ((T j : Time):ℝ) = S j := fun j => by
    rw [hTd]; exact Real.coe_toNNReal _ (by linarith [hS1 j])
  have hT1 : ∀ j, 1 ≤ T j := fun j => by
    rw [← NNReal.coe_le_coe, hT]; exact_mod_cast hS1 j
  have hTm : ∀ j, T j ≤ T (j+1) := fun j => by
    rw [← NNReal.coe_le_coe, hT, hT, hSs]; nlinarith [hS1 j]
  obtain ⟨a,had⟩ : ∃ a : ℕ → Time, a = fun j => min s (T j) := ⟨_,rfl⟩
  have ha : ∀ j, a j = min s (T j) := fun j => by rw [had]
  obtain ⟨Δ,hΔd⟩ : ∃ Δ : ℕ → ℝ, Δ = fun j : ℕ => min 1 (cs * b^p * (2:ℝ)^(-p*(j:ℝ))) := ⟨_,rfl⟩
  have hΔ : ∀ j, Δ j = min 1 (cs * b^p * (2:ℝ)^(-p*j)) := fun j => by rw [hΔd]
  have hbp : 0 < b^p := Real.rpow_pos_of_pos hb p
  have hΔ0 : ∀ j, 0 < Δ j := fun j => by
    rw [hΔ]; exact lt_min one_pos (mul_pos (mul_pos hcs hbp) (Real.rpow_pos_of_pos (by norm_num) _))
  have hΔ1 : ∀ j, Δ j ≤ 1 := fun j => by rw [hΔ]; exact min_le_left _ _
  have band : ∀ j, 0 < u j ∧ u j ≤ 1/2 := fun j => by
    obtain ⟨h₁,h₂,h₃,h₄,_⟩ := hu j
    exact ⟨by linarith,by linarith⟩
  obtain ⟨E,hEd⟩ : ∃ E : ℕ → ℝ, E = fun j =>
      C₀ * (1+(T j:ℝ))^C₀ * Real.exp (-(c₀ * (T j:ℝ) * (Δ j)^2)) := ⟨_,rfl⟩
  -- the comparisons at each level and bond, for both signs
  have key : ∀ (j m : ℕ), ∃ Fu Fd : Set ClockField,
      IsLocal (box s (min s (T (j+1))) (i+m) (C₀ * (min s (T (j+1)) : Time))) Fu ∧
      IsLocal (box s (min s (T (j+1))) (i+m) (C₀ * (min s (T (j+1)) : Time))) Fd ∧
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (N : Ω → Counts), Clocks P N →
        ((∀ᵐ ω ∂P, bond (N ω) s (a j) (u j) (i+m) <
            bond (N ω) s (a (j+1)) (u (j+1)) (i+m) → fieldOf (N ω) full ∈ Fu) ∧
          P.real {ω | fieldOf (N ω) full ∈ Fu} ≤ E j) ∧
        ((∀ᵐ ω ∂P, bond (N ω) s (a (j+1)) (-u (j+1)) (i+m) <
            bond (N ω) s (a j) (-u j) (i+m) → fieldOf (N ω) full ∈ Fd) ∧
          P.real {ω | fieldOf (N ω) full ∈ Fd} ≤ E j) := by
    intro j m
    obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := hu j
    have gap : Δ j ≤ min (β j - u (j+1)) (u j - β j) *
        (secant V (β j) (u j) - secant V (u (j+1)) (β j)) := by
      rw [hΔ]; exact (min_le_right _ _).trans h₅
    obtain ⟨Fu,lu,pu⟩ := level_test H hC₀ hV (hTm j) (hT1 j)
      (by rw [hT,hT,hSs]) (l₁:=a (j+1)) (l₂:=a j)
      (Or.inr ⟨ha (j+1),ha j⟩) (i+m) (w:=u (j+1)) (β:=β j) (z:=u j) (by linarith) h₂ h₃
      (by linarith) (hΔ0 j) (hΔ1 j) gap
    have gap' : Δ j ≤ min (-β j - -u j) (-u (j+1) - -β j) *
        (secant V (-β j) (-u (j+1)) - secant V (-u j) (-β j)) := by
      have e₁ : -β j - -u j = u j - β j := by ring
      have e₂ : -u (j+1) - -β j = β j - u (j+1) := by ring
      rw [secant_neg hVe, secant_neg hVe, e₁, e₂, min_comm, neg_sub_neg]
      exact gap
    obtain ⟨Fd,ld,pd⟩ := level_test H hC₀ hV (hTm j) (hT1 j)
      (by rw [hT,hT,hSs]) (l₁:=a j) (l₂:=a (j+1))
      (Or.inl ⟨ha j,ha (j+1)⟩) (i+m) (w:=-u j) (β:=-β j) (z:=-u (j+1)) (by linarith [(band j).2])
      (neg_lt_neg h₃) (neg_lt_neg h₂) (by linarith) (hΔ0 j) (hΔ1 j) gap'
    refine ⟨Fu,Fd,lu,ld,fun Ω _ P _ N h => ⟨?_,?_⟩⟩
    · rw [hEd]; exact pu Ω P N h
    · rw [hEd]; exact pd Ω P N h
  choose Fu Fd hlu hld hpr using key
  -- the straight scores at the first scale
  have hL : a 0 ≤ s := by rw [ha]; exact min_le_left _ _
  have hLY : ((a 0 : Time):ℝ) ≤ Y := by
    have h₁ : a 0 ≤ T 0 := by rw [ha]; exact min_le_right _ _
    have h₂ := NNReal.coe_le_coe.2 h₁
    rw [hT, hS0] at h₂
    exact h₂
  obtain ⟨Ff,hlf,hfin,hpf⟩ := first_test hB hK s (a 0) hL i n (σ:=u 0)
    (by rw [abs_le]; constructor <;> linarith [(band 0).1, (band 0).2]) hb hb1 hY hLY
  have hCA : C₀*A + 1 ≤ C := by rw [hC]; nlinarith
  have hCA' : A ≤ C := by rw [hC]; nlinarith
  have hC400 : 400 ≤ C := by rw [hC]; nlinarith
  have hC0 : 0 < C := by linarith
  refine ⟨fun j => (⋃ k : Fin n, Fu j k ∪ Fd j k) ∪ (if j = 0 then Ff else ∅),fun j => ?_,
    fun Ω _ P _ N h => ⟨?_,fun j => ?_⟩⟩
  · -- locality
    have hSj := hS1 j
    have time : min s (T (j+1)) ≤ (A * S j).toNNReal := by
      rw [Real.le_toNNReal_iff_coe_le (by positivity)]
      have h₁ : ((min s (T (j+1)) : Time):ℝ) ≤ T (j+1) := by exact_mod_cast min_le_right s (T (j+1))
      rw [hT, hSs] at h₁
      exact h₁
    have lev : ∀ k : Fin n, ∀ p : Tag, box s (min s (T (j+1))) (i+k) (C₀ * (min s (T (j+1)) : Time)) p ⊆
        box s (A * S j).toNNReal i (C * S j) p := by
      intro k
      refine box_mono time ?_
      have h₁ : ((min s (T (j+1)) : Time):ℝ) ≤ T (j+1) := by exact_mod_cast min_le_right s (T (j+1))
      rw [hT, hSs] at h₁
      have h₂ : ((k:ℕ):ℝ) ≤ n := by exact_mod_cast k.2.le
      have h₃ : (n:ℝ) ≤ S j := by rw [hS]; nlinarith [one_le_pow₀ hA1.le (n:=j)]
      have e : |(((i+(k:ℕ) : ℤ)):ℝ) - i| = ((k:ℕ):ℝ) := by
        push_cast; rw [add_sub_cancel_left, abs_of_nonneg (Nat.cast_nonneg _)]
      rw [e]
      nlinarith
    refine IsLocal.union (IsLocal.iUnion fun k => ((hlu j k).mono (lev k)).union
      ((hld j k).mono (lev k))) ?_
    by_cases hj : j = 0
    · rw [ite_eq_left hj]
      subst hj
      refine hlf.mono (box_mono ?_ ?_)
      · rw [Real.le_toNNReal_iff_coe_le (by positivity), hS0]; nlinarith
      · rw [sub_self, abs_zero, zero_add, hS0]
        have h₁ : (⌈73*Y⌉₊ : ℝ) ≤ 73*Y + 1 := (Nat.ceil_lt_add_one (by positivity)).le
        have h₂ : (n:ℝ) ≤ Y := by rw [hYd]; linarith
        nlinarith
    · rw [ite_eq_right hj]; exact isLocal_empty _
  · -- the cover
    have e₁ : ∀ᵐ ω ∂P, ∀ j k : ℕ, bond (N ω) s (a j) (u j) (i+k) <
        bond (N ω) s (a (j+1)) (u (j+1)) (i+k) → fieldOf (N ω) full ∈ Fu j k :=
      ae_all_iff.2 fun j => ae_all_iff.2 fun k => (hpr j k Ω P N h).1.1
    have e₂ : ∀ᵐ ω ∂P, ∀ j k : ℕ, bond (N ω) s (a (j+1)) (-u (j+1)) (i+k) <
        bond (N ω) s (a j) (-u j) (i+k) → fieldOf (N ω) full ∈ Fd j k :=
      ae_all_iff.2 fun j => ae_all_iff.2 fun k => (hpr j k Ω P N h).2.1
    filter_upwards [(depth_and_good h).2, e₁, e₂] with ω hgood hup hdn hbig
    by_contra hno
    rw [not_exists] at hno
    have nu : ∀ j, ∀ k < n, fieldOf (N ω) full ∉ Fu j k := fun j k hk hin =>
      hno j (Or.inl (mem_iUnion.2 ⟨⟨k,hk⟩,Or.inl hin⟩))
    have nd : ∀ j, ∀ k < n, fieldOf (N ω) full ∉ Fd j k := fun j k hk hin =>
      hno j (Or.inl (mem_iUnion.2 ⟨⟨k,hk⟩,Or.inr hin⟩))
    have nf : fieldOf (N ω) full ∉ Ff := fun hin => hno 0 (Or.inr (by rw [ite_eq_left rfl]; exact hin))
    obtain ⟨J,hJ⟩ : ∃ J, a J = s := by
      obtain ⟨J,hJ⟩ := pow_unbounded_of_one_lt (s:ℝ) hA1
      refine ⟨J,?_⟩
      rw [ha]
      refine min_eq_left ?_
      rw [← NNReal.coe_le_coe, hT, hS]
      have hAJ : A^J ≤ Y * A^J :=
        le_mul_of_one_le_left (pow_pos (lt_trans one_pos hA1) J).le hY
      linarith
    have fin : ∀ τ ∈ ({u 0,-u 0} : Finset ℝ), ∀ z ∈ ({i,i+n} : Finset ℤ),
        |straight (N ω) (s-a 0) s τ z - (a 0:ℝ)*V τ| ≤ b*Y/4 :=
      fun τ hτ z hz => hfin _ hgood nf τ hτ z hz
    have hd := flat_difference hgood s i n (a:=a) (σ:=u) (fun j => (band j).1.le) hJ
      (fun j k hk => not_lt.1 fun hlt => nu j k hk (hup j k hlt))
      (fun j k hk => not_lt.1 fun hlt => nd j k hk (hdn j k hlt))
      (fin (u 0) (by simp)) (fin (-u 0) (by simp))
    have hu0 := (hu 0).2.2.2.1
    have h0 := (band 0).1
    have hmul : u 0 * n ≤ b/2 * n := by gcongr
    have : b*x ≤ x := by nlinarith
    rw [hYd] at hd
    exact (not_lt.mpr (hd.trans (by nlinarith))) hbig
  · -- the probability
    have hSj := hS1 j
    have hTj := hT j
    obtain ⟨X,hXd⟩ : ∃ X : ℝ, X = Real.exp (-(c * b^(2*p) * S j * A^(-((j:ℝ)*om)))) := ⟨_,rfl⟩
    have hX0 : 0 < X := by rw [hXd]; exact Real.exp_pos _
    have hEj : E j ≤ C₀ * (1+S j)^C₀ * X := by
      rw [hEd, hXd]
      dsimp only
      rw [hT]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg ?_)) (by positivity)
      have hd := delta_sq hcs hb hb1 hp hom j
      rw [← hΔ, ← hA] at hd
      have hcle : c ≤ c₀*(min 1 cs)^2 := by rw [hc]; exact min_le_left _ _
      have hpos : 0 ≤ b^(2*p) * S j * A^(-((j:ℝ)*om)) := by
        have := Real.rpow_pos_of_pos hb (2*p)
        have := Real.rpow_pos_of_pos (lt_trans one_pos hA1) (-((j:ℝ)*om))
        positivity
      calc c * b^(2*p) * S j * A^(-((j:ℝ)*om)) = c * (b^(2*p) * S j * A^(-((j:ℝ)*om))) := by ring
        _ ≤ c₀*(min 1 cs)^2 * (b^(2*p) * S j * A^(-((j:ℝ)*om))) :=
            mul_le_mul_of_nonneg_right hcle hpos
        _ = c₀ * S j * ((min 1 cs)^2 * b^(2*p) * A^(-((j:ℝ)*om))) := by ring
        _ ≤ c₀ * S j * Δ j ^ 2 := by gcongr
    have hlev : P.real {ω | fieldOf (N ω) full ∈ ⋃ k : Fin n, Fu j k ∪ Fd j k} ≤
        n * (2 * (C₀ * (1+S j)^C₀ * X)) := by
      have e : {ω | fieldOf (N ω) full ∈ ⋃ k : Fin n, Fu j k ∪ Fd j k} =
          ⋃ k : Fin n, ({ω | fieldOf (N ω) full ∈ Fu j k} ∪ {ω | fieldOf (N ω) full ∈ Fd j k}) := by
        ext ω; simp only [mem_ofPred_eq, mem_iUnion, mem_union]
      rw [e]
      have step := measureReal_iUnion_fintype_le (μ:=P) (fun k : Fin n =>
        {ω | fieldOf (N ω) full ∈ Fu j k} ∪ {ω | fieldOf (N ω) full ∈ Fd j k})
      have each : ∀ k : Fin n, P.real ({ω | fieldOf (N ω) full ∈ Fu j k} ∪
          {ω | fieldOf (N ω) full ∈ Fd j k}) ≤ 2 * (C₀ * (1+S j)^C₀ * X) := fun k => by
        have h₁ := (hpr j k Ω P N h).1.2.trans hEj
        have h₂ := (hpr j k Ω P N h).2.2.trans hEj
        exact (measureReal_union_le _ _).trans (by linarith)
      refine step.trans ((Finset.sum_le_sum fun k _ => each k).trans (le_of_eq ?_))
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hfinal : P.real {ω | fieldOf (N ω) full ∈ (if j = 0 then Ff else ∅)} ≤ 4*K*(1+S j) * X := by
      by_cases hj : j = 0
      · rw [ite_eq_left hj]
        subst hj
        refine (hpf Ω P N h).trans ?_
        rw [hXd, hS0]
        simp only [Nat.cast_zero,zero_mul,neg_zero,Real.rpow_zero,mul_one]
        apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg ?_)) (by positivity)
        have hcG : c ≤ d/16 := by rw [hc]; exact min_le_right _ _
        have hh : b^(2*p) ≤ b^2 := by
          rw [← Real.rpow_natCast b 2]
          exact Real.rpow_le_rpow_of_exponent_ge hb hb1 (by push_cast; linarith)
        gcongr
      · rw [ite_eq_right hj]
        have e : {ω | fieldOf (N ω) full ∈ (∅ : Set ClockField)} = ∅ := rfl
        rw [e, measureReal_empty]; positivity
    have hn_le : (n:ℝ) ≤ S j := by rw [hS, hYd]; nlinarith [one_le_pow₀ hA1.le (n:=j)]
    have hC2 : 2*C₀ + 4*K ≤ C := by rw [hC]; nlinarith
    have hC3 : 1 + C₀ ≤ C := by linarith
    have e : {ω | fieldOf (N ω) full ∈ (⋃ k : Fin n, Fu j k ∪ Fd j k) ∪ (if j = 0 then Ff else ∅)} =
        {ω | fieldOf (N ω) full ∈ ⋃ k : Fin n, Fu j k ∪ Fd j k} ∪
          {ω | fieldOf (N ω) full ∈ (if j = 0 then Ff else ∅)} := rfl
    rw [e, ← hXd]
    exact (measureReal_union_le _ _).trans ((add_le_add hlev hfinal).trans
      (cover_sum hn_le hSj hC₀ hK hX0 hC2 hC3))

end TetrominoDeposition.Sh.AnchorTest
