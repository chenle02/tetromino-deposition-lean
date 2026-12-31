/-
Le Chen. The local cover from the spatial comparison. Book, Chapter 15 (L:power-local-cover).
-/
module

public import TetrominoDeposition.Cell.CoverNumbers

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set

namespace TetrominoDeposition.Cell

open Graphical

universe v

namespace Competition

open SpatialTest IncrementSupply

variable {α : unitInterval} {C₀ c₀ : ℝ} {V : ℝ → ℝ} {m : ℝ → Time → ℝ}

/-- The cover at one age, site, distance, band and allowance. -/
theorem cover_at (hα : 0 < (α:ℝ)) (H : ComparisonWith.{v} α C₀ c₀) (hC₀ : 0 < C₀) (hc₀ : 0 < c₀)
    (hV : ∀ (Ω : Type v) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : Ω → Counts) (B : Ω → Bits), MarkedClocks α P N B → velocity P N (marks ∘ B) = V)
    (hVe : ∀ x, V (-x) = V x)
    (hm : ∀ (Ω : Type v) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : Ω → Counts) (B : Ω → Bits), MarkedClocks α P N B → ∀ u T,
      ∫ ω, scoreFromZero N (marks ∘ B) .output u 0 T ω ∂P = m u T)
    {p cs om : ℝ} (hp : 1 ≤ p) (hcs : 0 < cs) (hom : 0 < om)
    (s : Time) (i : ℤ) (n : ℕ) (hn : 1 ≤ n) {b x : ℝ} (hb : 0 < b) (hb1 : b ≤ 1) (hx : 0 ≤ x)
    {u β : ℕ → ℝ} (hu : ∀ j : ℕ, 0 < u (j+1) ∧ u (j+1) < β j ∧ β j < u j ∧ u j ≤ b/2 ∧
      cs * b^p * (2:ℝ)^(-p*j) ≤ min (β j - u (j+1)) (u j - β j) *
        (secant V (β j) (u j) - secant V (u (j+1)) (β j)))
    {A G c C : ℝ} (hA : A = (4:ℝ)^(p/om)) (hG : G = gainBound α (1/2))
    (hc : c = min (c₀*(min 1 cs)^2/A) (1/(128*G^2))) (hC : C = C₀*A + A + 2*C₀ + 400) :
    ∃ F : ℕ → Set ClockField,
      (∀ j, IsLocal (box s (C * scaleAt (n+x) A j).toNNReal i (C * scaleAt (n+x) A j)) (F j)) ∧
      ∀ (Ω : Type v) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (N : Ω → Counts) (B : Ω → Bits), MarkedClocks α P N B →
        (∀ᵐ ω ∂P, b*n + x < |rest (N ω) (marks (B ω)) s (i+n) - rest (N ω) (marks (B ω)) s i| →
          ∃ j, fieldOf (N ω) (B ω) ∈ F j) ∧
        ∀ j, P.real {ω | fieldOf (N ω) (B ω) ∈ F j} ≤ C * (1 + scaleAt (n+x) A j)^C *
          Real.exp (-(c * b^(2*p) * scaleAt (n+x) A j * A^(-((j:ℝ)*om)))) := by
  classical
  have hA1 : 1 < A := by
    rw [hA]; exact Real.one_lt_rpow (by norm_num) (div_pos (by linarith) hom)
  have hG1 : 1 ≤ G := by rw [hG]; exact gainBound_ge α (by norm_num)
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
      C₀ * (1+(T j:ℝ))^2 * Real.exp (-(c₀ * (T j:ℝ)^2 * (Δ j)^2 / T (j+1))) := ⟨_,rfl⟩
  -- the comparisons at each level and bond, for both signs
  have key : ∀ (j m : ℕ), ∃ Fu Fd : Set ClockField,
      IsLocal (box s (min s (T (j+1))) (i+m) (C₀ * (min s (T (j+1)) : Time))) Fu ∧
      IsLocal (box s (min s (T (j+1))) (i+m) (C₀ * (min s (T (j+1)) : Time))) Fd ∧
      ∀ (Ω : Type v) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (N : Ω → Counts) (B : Ω → Bits), MarkedClocks α P N B →
        ((∀ᵐ ω ∂P, slopeAt (N ω) (B ω) s (a j) (u j) (i+m) <
            slopeAt (N ω) (B ω) s (a (j+1)) (u (j+1)) (i+m) → fieldOf (N ω) (B ω) ∈ Fu) ∧
          P.real {ω | fieldOf (N ω) (B ω) ∈ Fu} ≤ E j) ∧
        ((∀ᵐ ω ∂P, slopeAt (N ω) (B ω) s (a (j+1)) (-u (j+1)) (i+m) <
            slopeAt (N ω) (B ω) s (a j) (-u j) (i+m) → fieldOf (N ω) (B ω) ∈ Fd) ∧
          P.real {ω | fieldOf (N ω) (B ω) ∈ Fd} ≤ E j) := by
    intro j m
    obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := hu j
    have gap : Δ j ≤ min (β j - u (j+1)) (u j - β j) *
        (secant V (β j) (u j) - secant V (u (j+1)) (β j)) := by
      rw [hΔ]; exact (min_le_right _ _).trans h₅
    obtain ⟨Fu,lu,pu⟩ := level_test H hC₀ hc₀ hV (hTm j) (hT1 j) (l₁:=a (j+1)) (l₂:=a j)
      (Or.inr ⟨ha (j+1),ha j⟩) (i+m) (w:=u (j+1)) (β:=β j) (z:=u j) (by linarith) h₂ h₃
      (by linarith) (hΔ0 j) (hΔ1 j) gap
    have gap' : Δ j ≤ min (-β j - -u j) (-u (j+1) - -β j) *
        (secant V (-β j) (-u (j+1)) - secant V (-u j) (-β j)) := by
      have e₁ : -β j - -u j = u j - β j := by ring
      have e₂ : -u (j+1) - -β j = β j - u (j+1) := by ring
      rw [secant_neg hVe, secant_neg hVe, e₁, e₂, min_comm, neg_sub_neg]
      exact gap
    obtain ⟨Fd,ld,pd⟩ := level_test H hC₀ hc₀ hV (hTm j) (hT1 j) (l₁:=a j) (l₂:=a (j+1))
      (Or.inl ⟨ha j,ha (j+1)⟩) (i+m) (w:=-u j) (β:=-β j) (z:=-u (j+1)) (by linarith [(band j).2])
      (neg_lt_neg h₃) (neg_lt_neg h₂) (by linarith) (hΔ0 j) (hΔ1 j) gap'
    refine ⟨Fu,Fd,lu,ld,fun Ω _ P _ N B h => ⟨?_,?_⟩⟩
    · rw [hEd]; exact pu Ω P N B h
    · rw [hEd]; exact pd Ω P N B h
  choose Fu Fd hlu hld hpr using key
  -- the straight scores at the first scale
  have hL : a 0 ≤ s := by rw [ha]; exact min_le_left _ _
  have hLY : ((a 0 : Time):ℝ) ≤ Y := by
    have h₁ : a 0 ≤ T 0 := by rw [ha]; exact min_le_right _ _
    have h₂ := NNReal.coe_le_coe.2 h₁
    rw [hT, hS0] at h₂
    exact h₂
  obtain ⟨Ff,hlf,hpf⟩ := final_test hα hm s (a 0) hL i n (σ:=u 0) (r:=b*Y/4)
    (by rw [abs_le]; constructor <;> linarith [(band 0).1, (band 0).2]) (by positivity) hY hLY
  have hCA : C₀*A + 1 ≤ C := by rw [hC]; nlinarith
  have hCA' : A ≤ C := by rw [hC]; nlinarith
  have hC400 : 400 ≤ C := by rw [hC]; nlinarith
  have hC0 : 0 < C := by linarith
  refine ⟨fun j => (⋃ k : Fin n, Fu j k ∪ Fd j k) ∪ (if j = 0 then Ff else ∅),fun j => ?_,
    fun Ω _ P _ N B h => ⟨?_,fun j => ?_⟩⟩
  · -- locality
    have hSj := hS1 j
    have time : min s (T (j+1)) ≤ (C * S j).toNNReal := by
      rw [Real.le_toNNReal_iff_coe_le (by positivity)]
      have h₁ : ((min s (T (j+1)) : Time):ℝ) ≤ T (j+1) := by exact_mod_cast min_le_right s (T (j+1))
      rw [hT, hSs] at h₁
      nlinarith
    have lev : ∀ k : Fin n, ∀ p : Tag, box s (min s (T (j+1))) (i+k) (C₀ * (min s (T (j+1)) : Time)) p ⊆
        box s (C * S j).toNNReal i (C * S j) p := by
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
    have e₁ : ∀ᵐ ω ∂P, ∀ j k : ℕ, slopeAt (N ω) (B ω) s (a j) (u j) (i+k) <
        slopeAt (N ω) (B ω) s (a (j+1)) (u (j+1)) (i+k) → fieldOf (N ω) (B ω) ∈ Fu j k :=
      ae_all_iff.2 fun j => ae_all_iff.2 fun k => (hpr j k Ω P N B h).1.1
    have e₂ : ∀ᵐ ω ∂P, ∀ j k : ℕ, slopeAt (N ω) (B ω) s (a (j+1)) (-u (j+1)) (i+k) <
        slopeAt (N ω) (B ω) s (a j) (-u j) (i+k) → fieldOf (N ω) (B ω) ∈ Fd j k :=
      ae_all_iff.2 fun j => ae_all_iff.2 fun k => (hpr j k Ω P N B h).2.1
    filter_upwards [(depth_and_good h.1).2, e₁, e₂, (hpf Ω P N B h).1] with ω hgood hup hdn hfin hbig
    by_contra hno
    rw [not_exists] at hno
    have nu : ∀ j, ∀ k < n, fieldOf (N ω) (B ω) ∉ Fu j k := fun j k hk hin =>
      hno j (Or.inl (mem_iUnion.2 ⟨⟨k,hk⟩,Or.inl hin⟩))
    have nd : ∀ j, ∀ k < n, fieldOf (N ω) (B ω) ∉ Fd j k := fun j k hk hin =>
      hno j (Or.inl (mem_iUnion.2 ⟨⟨k,hk⟩,Or.inr hin⟩))
    have nf : fieldOf (N ω) (B ω) ∉ Ff := fun hin => hno 0 (Or.inr (by rw [ite_eq_left rfl]; exact hin))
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
        |lineScore (N ω) (marks (B ω)) z ⟨(s-a 0,s),tsub_le_self⟩ .output τ -
          m τ (s-(s-a 0))| ≤ b*Y/4 := by
      intro τ hτ z hz
      by_contra hgt
      exact nf (hfin ⟨z,hz,τ,hτ,(not_le.1 hgt).le⟩)
    have hd := flat_difference hgood (B ω) s i n (a:=a) (σ:=u) (fun j => (band j).1.le) hJ
      (fun j k hk => not_lt.1 fun hlt => nu j k hk (hup j k hlt))
      (fun j k hk => not_lt.1 fun hlt => nd j k hk (hdn j k hlt))
      (fin (u 0) (by simp)) (fin (-u 0) (by simp))
    have hu0 := (hu 0).2.2.2.1
    have h0 := (band 0).1
    have : u 0 * n ≤ b/2 * n := by gcongr
    have : b*x ≤ x := by nlinarith
    rw [hYd] at hd
    nlinarith
  · -- the probability
    have hSj := hS1 j
    have hTj := hT j
    obtain ⟨X,hXd⟩ : ∃ X : ℝ, X = Real.exp (-(c * b^(2*p) * S j * A^(-((j:ℝ)*om)))) := ⟨_,rfl⟩
    have hX0 : 0 < X := by rw [hXd]; exact Real.exp_pos _
    have hEj : E j ≤ C₀ * (1+S j)^2 * X := by
      rw [hEd, hXd]
      dsimp only
      rw [hT, hT, hSs]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg ?_)) (by positivity)
      have hd := delta_sq hcs hb hb1 hp hom j
      rw [← hΔ, ← hA] at hd
      have hcle : c ≤ c₀*(min 1 cs)^2/A := by rw [hc]; exact min_le_left _ _
      have hpos : 0 ≤ b^(2*p) * S j * A^(-((j:ℝ)*om)) := by
        have := Real.rpow_pos_of_pos hb (2*p)
        have := Real.rpow_pos_of_pos (lt_trans one_pos hA1) (-((j:ℝ)*om))
        positivity
      have e : c₀ * S j ^ 2 * Δ j ^ 2 / (A * S j) = c₀ * S j * Δ j ^ 2 / A := by
        field_simp
      rw [e]
      calc c * b^(2*p) * S j * A^(-((j:ℝ)*om)) = c * (b^(2*p) * S j * A^(-((j:ℝ)*om))) := by ring
        _ ≤ c₀*(min 1 cs)^2/A * (b^(2*p) * S j * A^(-((j:ℝ)*om))) :=
            mul_le_mul_of_nonneg_right hcle hpos
        _ = c₀ * S j * ((min 1 cs)^2 * b^(2*p) * A^(-((j:ℝ)*om))) / A := by ring
        _ ≤ c₀ * S j * Δ j ^ 2 / A := by gcongr
    have hlev : P.real {ω | fieldOf (N ω) (B ω) ∈ ⋃ k : Fin n, Fu j k ∪ Fd j k} ≤
        n * (2 * (C₀ * (1+S j)^2 * X)) := by
      have e : {ω | fieldOf (N ω) (B ω) ∈ ⋃ k : Fin n, Fu j k ∪ Fd j k} =
          ⋃ k : Fin n, ({ω | fieldOf (N ω) (B ω) ∈ Fu j k} ∪ {ω | fieldOf (N ω) (B ω) ∈ Fd j k}) := by
        ext ω; simp only [mem_ofPred_eq, mem_iUnion, mem_union]
      rw [e]
      have step := measureReal_iUnion_fintype_le (μ:=P) (fun k : Fin n =>
        {ω | fieldOf (N ω) (B ω) ∈ Fu j k} ∪ {ω | fieldOf (N ω) (B ω) ∈ Fd j k})
      have each : ∀ k : Fin n, P.real ({ω | fieldOf (N ω) (B ω) ∈ Fu j k} ∪
          {ω | fieldOf (N ω) (B ω) ∈ Fd j k}) ≤ 2 * (C₀ * (1+S j)^2 * X) := fun k => by
        have h₁ := (hpr j k Ω P N B h).1.2.trans hEj
        have h₂ := (hpr j k Ω P N B h).2.2.trans hEj
        exact (measureReal_union_le _ _).trans (by linarith)
      refine step.trans ((Finset.sum_le_sum fun k _ => each k).trans (le_of_eq ?_))
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hfinal : P.real {ω | fieldOf (N ω) (B ω) ∈ (if j = 0 then Ff else ∅)} ≤ 10 * X := by
      by_cases hj : j = 0
      · rw [ite_eq_left hj]
        subst hj
        refine (hpf Ω P N B h).2.trans ?_
        have hcG : c ≤ 1/(128*G^2) := by rw [hc]; exact min_le_right _ _
        have := final_exp hb hb1 hY hG1 hp hcG
        rw [hXd, hS0]
        rw [hG] at this
        simpa only [Nat.cast_zero, zero_mul, neg_zero, Real.rpow_zero, mul_one] using this
      · rw [ite_eq_right hj]
        have e : {ω | fieldOf (N ω) (B ω) ∈ (∅ : Set ClockField)} = ∅ := rfl
        rw [e, measureReal_empty]; positivity
    have hn_le : (n:ℝ) ≤ S j := by rw [hS, hYd]; nlinarith [one_le_pow₀ hA1.le (n:=j)]
    have hC2 : 2*C₀ + 10 ≤ C := by rw [hC]; nlinarith
    have hC3 : (3:ℝ) ≤ C := by linarith
    have e : {ω | fieldOf (N ω) (B ω) ∈ (⋃ k : Fin n, Fu j k ∪ Fd j k) ∪ (if j = 0 then Ff else ∅)} =
        {ω | fieldOf (N ω) (B ω) ∈ ⋃ k : Fin n, Fu j k ∪ Fd j k} ∪
          {ω | fieldOf (N ω) (B ω) ∈ (if j = 0 then Ff else ∅)} := rfl
    rw [e, ← hXd]
    exact (measureReal_union_le _ _).trans ((add_le_add hlev hfinal).trans
      (prob_sum hn_le hSj hC₀ hX0 hC2 hC3))

end Competition

open Competition SpatialTest

theorem coverFromComparison : CoverFromComparison.{v} := by
  intro α hα hs hcmp
  obtain ⟨V,hV⟩ := speed_exists.{v} α
  obtain ⟨m,hm⟩ := mean_exists.{v} α
  obtain ⟨hVe,p,cs,hp,hcs,slopes⟩ := slope_data hα hs hV
  obtain ⟨C₀,c₀,hC₀,hc₀,H⟩ := hcmp
  have H' : ComparisonWith.{v} α C₀ c₀ := H
  have hG1 : 1 ≤ gainBound α (1/2) := gainBound_ge α (by norm_num)
  refine ⟨2*p,by linarith,fun om h0 h1 => ?_⟩
  have hA1 : 1 < (4:ℝ)^(p/om) := Real.one_lt_rpow (by norm_num) (div_pos (by linarith) h0)
  refine ⟨(4:ℝ)^(p/om),C₀*(4:ℝ)^(p/om) + (4:ℝ)^(p/om) + 2*C₀ + 400,
    min (c₀*(min 1 cs)^2/(4:ℝ)^(p/om)) (1/(128*(gainBound α (1/2))^2)),hA1,by positivity,
    lt_min (by have := lt_min one_pos hcs; positivity) (by positivity),?_⟩
  intro s i n hn b x hb hb1 hx
  obtain ⟨u,β,hu⟩ := slopes b ⟨hb,hb1⟩
  exact cover_at hα H' hC₀ hc₀ hV hVe hm hp hcs h0 s i n hn hb hb1 hx hu rfl rfl rfl rfl

end TetrominoDeposition.Cell
