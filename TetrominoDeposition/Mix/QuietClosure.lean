/-
Le Chen. Quiet pairs of sites are easy to find: the proof of QuietEnds. The words of a window
have an exponential total mass for every product weight on the letters. By inclusion and
exclusion disjoint sets of letters are all hit with the product of the probabilities.
-/
module

public import TetrominoDeposition.Mix.QuietTarget
public import TetrominoDeposition.Cell.WindowWordsClosure
public import TetrominoDeposition.Cell.OneColumnMass

@[expose] public section
noncomputable section

open MeasureTheory Finset

namespace TetrominoDeposition.Mix

open Graphical Cell Competition

section Lists

variable {E : Type*} [Fintype E]

/-- The exponential series over all finite lists, for a product weight. -/
lemma list_exp {f : E → ℝ} (hf : ∀ z, 0 ≤ f z) {h : ℝ} (hh : 0 ≤ h) :
    HasSum (fun V : List E => h^V.length/V.length.factorial*(V.map f).prod)
      (Real.exp (h*∑ z, f z)) := by
  rw [← (List.equivSigmaTuple (α:=E)).symm.hasSum_iff]
  have hs (n : ℕ) : HasSum (fun g : Fin n → E => h^n/n.factorial*∏ i, f (g i))
      ((h*∑ z, f z)^n/n.factorial) := by
    have := hasSum_fintype (fun g : Fin n → E => h^n/n.factorial*∏ i, f (g i))
    rwa [← mul_sum,← Fintype.sum_pow f n,div_mul_eq_mul_div,← mul_pow] at this
  have he : ((fun V : List E => h^V.length/V.length.factorial*(V.map f).prod) ∘
      (List.equivSigmaTuple (α:=E)).symm) =
      fun q : Σ n, Fin n → E => h^q.1/q.1.factorial*∏ i, f (q.2 i) := by
    funext ⟨n,g⟩
    simp [List.equivSigmaTuple,List.map_ofFn,List.prod_ofFn]
  rw [he]
  have ht : HasSum (fun n : ℕ => (h*∑ z, f z)^n/n.factorial) (Real.exp (h*∑ z, f z)) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp _
  refine HasSum.sigma_of_hasSum ht hs ((summable_sigma_of_nonneg ?_).2 ⟨fun n => (hs n).summable,?_⟩)
  · rintro ⟨n,g⟩
    have := prod_nonneg fun i (_ : i ∈ univ) => hf (g i)
    positivity
  · simpa only [(hs _).tsum_eq] using ht.summable

variable [DecidableEq E]

/-- The weight that is zero as soon as the list has a letter of D. -/
def misses (D : Finset E) (V : List E) : ℝ := (V.map fun z => if z ∈ D then 0 else 1).prod

omit [Fintype E] in
lemma misses_eq (D : Finset E) (V : List E) :
    misses D V = if ∃ z ∈ V, z ∈ D then 0 else 1 := by
  induction V with
  | nil => simp [misses]
  | cons a V ih =>
    have : misses D (a :: V) = (if a ∈ D then 0 else 1)*misses D V := by simp [misses]
    rw [this,ih]
    by_cases ha : a ∈ D <;> simp [ha]

omit [Fintype E] in
lemma misses_prod {κ : Type*} [DecidableEq κ] (D : κ → Finset E) (S : Finset κ) (V : List E) :
    ∏ j ∈ S, misses (D j) V = misses (S.biUnion D) V := by
  simp only [misses_eq,mem_biUnion]
  by_cases h : ∃ z ∈ V, ∃ j ∈ S, z ∈ D j
  · rw [ite_eq_left h]
    obtain ⟨z,hz,j,hj,hd⟩ := h
    exact prod_eq_zero hj (ite_eq_left ⟨z,hz,hd⟩)
  · rw [ite_eq_right h]
    exact prod_eq_one fun j hj => ite_eq_right fun ⟨z,hz,hd⟩ => h ⟨z,hz,j,hj,hd⟩

end Lists

variable {H : ℕ} [NeZero H] {α : unitInterval}

lemma mark_total : ∑ z : Label H, markWeight α z.2 = H := by
  rw [Fintype.sum_prod_type]
  simp [markWeight,ZMod.card]

lemma mark_nonneg (e : Bool) : 0 ≤ markWeight α e := by
  cases e
  · simpa [markWeight] using α.2.2
  · simpa [markWeight] using α.2.1

/-- The mass of the words without a letter of D. -/
lemma misses_mass (h : Time) (D : Finset (Label H)) :
    HasSum (fun V => wordMass α h V*misses D V)
      (Real.exp (-((h:ℝ)*∑ z ∈ D, markWeight α z.2))) := by
  have key := (list_exp (f:=fun z : Label H => markWeight α z.2*if z ∈ D then 0 else 1)
    (fun z => mul_nonneg (mark_nonneg _) (by split_ifs <;> norm_num)) (NNReal.coe_nonneg h)).mul_left
      (Real.exp (-((H:ℝ)*h)))
  have hs : ∑ z : Label H, markWeight α z.2*(if z ∈ D then 0 else 1) =
      H - ∑ z ∈ D, markWeight α z.2 := by
    rw [← mark_total (α:=α),eq_sub_iff_add_eq,← sum_filter_add_sum_filter_not univ (· ∈ D),
      add_comm,← sum_filter_add_sum_filter_not univ (· ∈ D) fun z : Label H => markWeight α z.2]
    have h₁ : ∑ z with z ∈ D, markWeight α z.2*(if z ∈ D then (0:ℝ) else 1) = 0 :=
      sum_eq_zero fun z hz => by rw [ite_eq_left (mem_filter.1 hz).2,mul_zero]
    have h₂ : ∑ z with z ∉ D, markWeight α z.2*(if z ∈ D then (0:ℝ) else 1) =
        ∑ z with z ∉ D, markWeight α z.2 :=
      sum_congr rfl fun z hz => by rw [ite_eq_right (mem_filter.1 hz).2,mul_one]
    rw [h₁,h₂,zero_add,filter_mem_eq_inter,univ_inter]
  rw [hs,← Real.exp_add] at key
  convert key using 1
  · funext V
    rw [List.prod_map_mul]
    unfold wordMass misses
    ring
  · congr 1
    ring

/-- **All of k disjoint sets of letters are hit** with the product of the probabilities. -/
theorem hit_mass (h : Time) (D : ℕ → Finset (Label H)) (k : ℕ)
    (hd : ∀ i j, i ≠ j → Disjoint (D i) (D j)) :
    HasSum (fun V => wordMass α h V*∏ j ∈ range k, (1-misses (D j) V))
      (∏ j ∈ range k, (1-Real.exp (-((h:ℝ)*∑ z ∈ D j, markWeight α z.2)))) := by
  have expand (x : ℕ → ℝ) : ∏ j ∈ range k, (1-x j) =
      ∑ S ∈ (range k).powerset, (-1)^S.card*∏ j ∈ S, x j := by
    have := prod_add (fun j => -x j) (fun _ => 1) (range k)
    simp only [prod_const_one,mul_one,prod_neg] at this
    rw [← this]
    exact prod_congr rfl fun j _ => by ring
  have key := hasSum_sum (s:=(range k).powerset) fun S _ =>
    (misses_mass (α:=α) h (S.biUnion D)).mul_left ((-1)^S.card)
  convert key using 1
  · funext V
    rw [expand,mul_sum]
    refine sum_congr rfl fun S _ => ?_
    rw [misses_prod]
    ring
  · rw [expand]
    refine sum_congr rfl fun S _ => ?_
    rw [sum_biUnion fun i _ j _ hij => hd i j hij,mul_sum,← sum_neg_distrib,Real.exp_sum]

section Window

universe v

variable {Ω : Type v} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Bits} {a : ℤ} {s t : Time}

/-- The probability of a set of words of one window is the sum of their masses. -/
lemma window_sum (g : MarkedClocks α P N B) (hst : s ≤ t) (C : List (Label H) → Prop)
    [DecidablePred C] :
    P.real {ω | C (windowWord a H (N ω) (B ω) s t)} =
      ∑' V, if C V then wordMass α (t-s) V else 0 := by
  let : MeasurableSpace (List (Label H)) := ⊤
  have : MeasurableSingletonClass (List (Label H)) := ⟨fun _ => trivial⟩
  obtain ⟨_,hm,h₀,hl⟩ := (windowWords.{v} a H s t t hst le_rfl).2 α Ω P N B g
  replace hm : Measurable fun ω => windowWord a H (N ω) (B ω) s t := hm
  replace h₀ : Measurable fun ω => windowWord a H (N ω) (B ω) 0 s := h₀
  have mV (V : List (Label H)) : MeasurableSet {ω | windowWord a H (N ω) (B ω) s t = V} :=
    hm (measurableSet_singleton V)
  have mW (W : List (Label H)) : MeasurableSet {ω | windowWord a H (N ω) (B ω) 0 s = W} :=
    h₀ (measurableSet_singleton W)
  have hone : ∑' W : List (Label H), wordMass α s W = 1 := by
    simpa [misses] using (misses_mass (H:=H) (α:=α) s ∅).tsum_eq
  have hb (n : Counts) (b : Bits) : windowWord a H n b t t = [] := by simp [windowWord]
  have he : wordMass α 0 ([] : List (Label H)) = 1 := by simp [wordMass]
  have hp (V : List (Label H)) :
      P.real {ω | windowWord a H (N ω) (B ω) s t = V} = wordMass α (t-s) V := by
    rw [atom_sum (f:=fun ω => windowWord a H (N ω) (B ω) 0 s) (mV V) mW]
    have hq (W : List (Label H)) := hl [] V W
    simp only [hb,true_and,tsub_self,he,one_mul] at hq
    refine (tsum_congr hq).trans ?_
    rw [tsum_mul_left,hone,mul_one]
  have hc : MeasurableSet {ω | C (windowWord a H (N ω) (B ω) s t)} :=
    hm (MeasurableSpace.measurableSet_top (s:={V | C V}))
  rw [atom_sum (f:=fun ω => windowWord a H (N ω) (B ω) s t) hc mV]
  refine tsum_congr fun V => ?_
  split_ifs with hV
  · rw [← hp V]
    congr 1
    ext ω
    refine ⟨fun h => h.2,fun h => ⟨?_,h⟩⟩
    have h' : windowWord a H (N ω) (B ω) s t = V := h
    change C _
    rwa [h']
  · rw [show {ω | ω ∈ {ω | C (windowWord a H (N ω) (B ω) s t)} ∧
        windowWord a H (N ω) (B ω) s t = V} = ∅ from ?_,measureReal_empty]
    ext ω
    simp only [Set.mem_ofPred_eq,Set.mem_empty_iff_false,iff_false,not_and]
    intro h₁ h₂
    exact hV (h₂ ▸ h₁)

end Window

/-- The sticky letters that touch the pair (m,m+1). -/
def pairLetters (a : ℤ) (H : ℕ) [NeZero H] (m : ℤ) : Finset (Label H) :=
  univ.filter fun z => z.2 = true ∧ ((decode a z).1 = some m ∨ (decode a z).1 = some (m+1))

lemma decode_site {a m : ℤ} {z : Label H} (h : (decode a z).1 = some m) :
    a+z.1.val = m := by
  unfold decode at h
  by_cases hz : z.1.val+1 < H
  · simpa [hz] using h
  · simp [hz] at h

lemma pair_weight (a m : ℤ) : ∑ z ∈ pairLetters a H m, markWeight α z.2 ≤ 2*(α:ℝ) := by
  have h₁ : ∑ z ∈ pairLetters a H m, markWeight α z.2 = (pairLetters a H m).card*(α:ℝ) := by
    rw [← nsmul_eq_mul,← sum_const]
    exact sum_congr rfl fun z hz => by rw [(mem_filter.1 hz).2.1]; rfl
  have h₂ : (pairLetters a H m).card ≤ ({some m,some (m+1)} : Finset (Option ℤ)).card := by
    refine card_le_card_of_injOn (fun z => (decode a z).1) (fun z hz => ?_) fun z hz y hy e => ?_
    · simpa using (mem_filter.1 hz).2.2
    · have hz' := (mem_filter.1 (mem_coe.1 hz)).2
      have hy' := (mem_filter.1 (mem_coe.1 hy)).2
      obtain ⟨n,hn⟩ : ∃ n, (decode a z).1 = some n := hz'.2.elim (fun h => ⟨_,h⟩) fun h => ⟨_,h⟩
      have e₁ := decode_site hn
      have e₂ := decode_site (e.symm.trans hn)
      exact Prod.ext (ZMod.val_injective H (by omega)) (hz'.1.trans hy'.1.symm)
  have h₃ : ((pairLetters a H m).card:ℝ) ≤ 2 := by exact_mod_cast h₂.trans card_le_two
  rw [h₁]
  exact mul_le_mul_of_nonneg_right h₃ α.2.1

lemma pair_disjoint (a d : ℤ) (i j : ℕ) (hij : i ≠ j) :
    Disjoint (pairLetters a H (d+2*i)) (pairLetters a H (d+2*j)) := by
  refine disjoint_left.2 fun z hz hy => ?_
  have h₁ := (mem_filter.1 hz).2.2
  have h₂ := (mem_filter.1 hy).2.2
  rcases h₁ with h₁|h₁ <;> rcases h₂ with h₂|h₂ <;>
    · have e₁ := decode_site h₁
      have e₂ := decode_site h₂
      omega

lemma hit_of_not_quiet {a m : ℤ} {V : List (Label H)} (h : ¬ Quiet m (V.map (decode a))) :
    ∃ z ∈ V, z ∈ pairLetters a H m := by
  by_contra hc
  refine h fun y hy hs => ?_
  obtain ⟨z,hz,rfl⟩ := List.mem_map.1 hy
  have := fun h' => hc ⟨z,hz,mem_filter.2 ⟨mem_univ _,hs,h'⟩⟩
  exact ⟨fun e => this (.inl e),fun e => this (.inr e)⟩

universe v

/-- **Quiet ends**, with c = e^(-2)/2 and C = e^c. -/
theorem quietEnds : QuietEnds.{v} := by
  classical
  refine ⟨Real.exp (-2)/2,Real.exp (Real.exp (-2)/2),by positivity,by positivity,?_⟩
  intro α Ω _ P _ N B g a H _ s t hst hα d L
  let D : ℕ → Finset (Label H) := fun j => pairLetters a H (d+2*j)
  let k := L/2
  have hsum := hit_mass (α:=α) (t-s) D k (pair_disjoint a d)
  have hn (V : List (Label H)) : 0 ≤ wordMass α (t-s) V := by
    have h₁ : 0 ≤ (V.map fun z => markWeight α z.2).prod := by
      refine List.prod_nonneg fun x hx => ?_
      obtain ⟨z,_,rfl⟩ := List.mem_map.1 hx
      exact mark_nonneg _
    have h₂ := NNReal.coe_nonneg (t-s)
    unfold wordMass
    positivity
  have h01 (j : ℕ) (V : List (Label H)) : 0 ≤ 1-misses (D j) V := by
    rw [misses_eq]
    split_ifs <;> norm_num
  have hle : P.real {ω | ∀ m : ℤ, d ≤ m → m < d+L →
      ¬ Quiet m (windowLaunches a H (N ω) (B ω) s t)} ≤
      ∏ j ∈ range k, (1-Real.exp (-(((t-s : Time):ℝ)*∑ z ∈ D j, markWeight α z.2))) := by
    have hw := window_sum (a:=a) (H:=H) g hst fun V => ∀ m : ℤ, d ≤ m → m < d+L →
      ¬ Quiet m (V.map (decode a))
    refine hw.trans_le ?_
    rw [← hsum.tsum_eq]
    have hcmp (V : List (Label H)) : (if ∀ m : ℤ, d ≤ m → m < d+L →
        ¬ Quiet m (V.map (decode a)) then wordMass α (t-s) V else 0) ≤
        wordMass α (t-s) V*∏ j ∈ range k, (1-misses (D j) V) := by
      split_ifs with hV
      · rw [prod_eq_one,mul_one]
        intro j hj
        have hj' := mem_range.1 hj
        rw [misses_eq,ite_eq_left (hit_of_not_quiet (hV (d+2*j) (by omega) (by omega))),sub_zero]
      · exact mul_nonneg (hn V) (prod_nonneg fun j _ => h01 j V)
    refine Summable.tsum_le_tsum hcmp (hsum.summable.of_nonneg_of_le (fun V => ?_) hcmp)
      hsum.summable
    split_ifs
    exacts [hn V,le_rfl]
  refine hle.trans ?_
  have hts : ((t-s : Time):ℝ) = (t:ℝ)-s := NNReal.coe_sub hst
  have hf (j : ℕ) : 1-Real.exp (-(((t-s : Time):ℝ)*∑ z ∈ D j, markWeight α z.2)) ≤
      Real.exp (-Real.exp (-2)) := by
    have h₁ := mul_le_mul_of_nonneg_left (pair_weight (H:=H) (α:=α) a (d+2*j)) (NNReal.coe_nonneg (t-s))
    have h₂ : Real.exp (-2) ≤ Real.exp (-(((t-s : Time):ℝ)*∑ z ∈ D j, markWeight α z.2)) := by
      refine Real.exp_le_exp.2 (neg_le_neg (h₁.trans ?_))
      change ((t-s : Time):ℝ)*(2*(α:ℝ)) ≤ 2
      rw [hts]
      linarith
    linarith [Real.add_one_le_exp (-Real.exp (-2))]
  have hp : ∏ j ∈ range k, (1-Real.exp (-(((t-s : Time):ℝ)*∑ z ∈ D j, markWeight α z.2))) ≤
      Real.exp (-Real.exp (-2))^k := by
    have : ∏ j ∈ range k, Real.exp (-Real.exp (-2)) = Real.exp (-Real.exp (-2))^k := by simp
    rw [← this]
    gcongr with j _
    · exact fun j _ => sub_nonneg.2 (Real.exp_le_one_iff.2 (neg_nonpos.2
        (mul_nonneg (NNReal.coe_nonneg _) (sum_nonneg fun z _ => mark_nonneg _))))
    · exact hf j
  refine hp.trans ?_
  rw [← Real.exp_natCast_mul,← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have hk : (L:ℝ) ≤ 2*k+1 := by
    have : L ≤ 2*k+1 := by omega
    exact_mod_cast this
  nlinarith [Real.exp_pos (-2)]

end TetrominoDeposition.Mix
