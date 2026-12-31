/-
Le Chen. The gain at each price from the gain in one window. Book, Chapter 14 (L:power-log).
-/
module

public import TetrominoDeposition.Mix.FirstFound
public import TetrominoDeposition.Mix.PayConstants
public import TetrominoDeposition.Mix.GoodClosure
public import TetrominoDeposition.Mix.WindowLaw
public import TetrominoDeposition.Cell.SafePayment

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter
open scoped Topology

namespace TetrominoDeposition.Mix

open Graphical Cell Competition

universe v

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Bits} {α : unitInterval} {n : Counts} {y : ℤ} {u b g Λ r : ℝ}
  {l M q : ℕ} {h : Time}

/-- The first crossing lies in one window only. -/
lemma window_once {b' : Bits} (hn : regular n) (hy : 1 ≤ y) {j k : ℕ} (hjk : j < k)
    (hk : k < M) {A A' : List Launch} {i i' : ℤ} (d : ℤ) (L : ℕ) [NeZero L]
    (h₁ : CrossesIn y u b (sliceWord d L n b' (j*h+h) (M*h)) (sliceWord d L n b' (j*h) (j*h+h))
      (sliceWord d L n b' 0 (j*h)) A i)
    (h₂ : CrossesIn y u b (sliceWord d L n b' (k*h+h) (M*h)) (sliceWord d L n b' (k*h) (k*h+h))
      (sliceWord d L n b' 0 (k*h)) A' i') : False := by
  obtain ⟨D,hV,hf⟩ := h₁
  obtain ⟨D',hV',hf'⟩ := h₂
  have hle {j : ℕ} (hj : j < M) : (j:Time)*h+h ≤ M*h := by
    rw [← grid_next]
    gcongr
    omega
  have e₁ := slice_append hn b' d L (le_self_add (a:=(j:Time)*h) (b:=h)) (hle (hjk.trans hk))
  have e₂ := slice_append hn b' d L (le_self_add (a:=(k:Time)*h) (b:=h)) (hle hk)
  have e := e₁.symm.trans e₂
  rw [hV,hV'] at e
  obtain ⟨-,-,hD⟩ := first_unique y u b _ _ _ _ i i' hy (by simpa using e) hf hf'
  have hjk' : (j:Time)*h+h ≤ k*h := by
    rw [← grid_next]
    gcongr
    omega
  have e₃ := window_join (d:=d) (L:=L) (B:=b') hn zero_le hjk'
  have e₄ := window_join (d:=d) (L:=L) (B:=b') hn zero_le (le_self_add (a:=(j:Time)*h) (b:=h))
  have hl := congrArg List.length hD
  rw [e₃,e₄,hV] at hl
  simp only [List.length_append,List.length_cons] at hl
  omega

/-- The found event in some window of the qth packet. -/
def foundSet (α : unitInterval) (N : Ω → Counts) (B : Ω → Bits) (h : Time) (M l : ℕ)
    (Λ r : ℝ) (y : ℤ) (u b g : ℝ) (q : ℕ) : Set Ω :=
  {ω | ∃ j < M, FoundIn α h (-q:ℤ) (2*q+2) l Λ r y u b g
    (sliceWord (-q:ℤ) (2*q+2) (N ω) (B ω) (j*h+h) (M*h))
    (sliceWord (-q:ℤ) (2*q+2) (N ω) (B ω) (j*h) (j*h+h))
    (sliceWord (-q:ℤ) (2*q+2) (N ω) (B ω) 0 (j*h))}

/-- The found events of all windows cost one net gain. -/
lemma found_net (mk : MarkedClocks α P N B) (hy : 1 ≤ y) {a C : ℝ} (hC : 0 ≤ C)
    (ha : 0 ≤ a) (q : ℕ)
    (pay : ∀ j < M, a*P.real {ω | FoundIn α h (-q:ℤ) (2*q+2) l Λ r y u b g
        (sliceWord (-q:ℤ) (2*q+2) (N ω) (B ω) (j*h+h) (M*h))
        (sliceWord (-q:ℤ) (2*q+2) (N ω) (B ω) (j*h) (j*h+h))
        (sliceWord (-q:ℤ) (2*q+2) (N ω) (B ω) 0 (j*h))} ≤
      C*P.real {ω | NewIn y u b g
        (sliceWord (-q:ℤ) (2*q+2) (N ω) (B ω) (j*h+h) (M*h))
        (sliceWord (-q:ℤ) (2*q+2) (N ω) (B ω) (j*h) (j*h+h))
        (sliceWord (-q:ℤ) (2*q+2) (N ω) (B ω) 0 (j*h))}) :
    a*P.real (foundSet α N B h M l Λ r y u b g q) ≤
      C*P.real {ω | netGain y u b g (packet (M*h) q (N ω) (B ω))} := by
  classical
  let X := fun s t ω => sliceWord (-q:ℤ) (2*q+2) (N ω) (B ω) s t
  let F := fun j : ℕ => {ω | FoundIn α h (-q:ℤ) (2*q+2) l Λ r y u b g
    (X (j*h+h) (M*h) ω) (X (j*h) (j*h+h) ω) (X 0 (j*h) ω)}
  let W := fun j : ℕ => {ω | NewIn y u b g
    (X (j*h+h) (M*h) ω) (X (j*h) (j*h+h) ω) (X 0 (j*h) ω)}
  have hle {j : ℕ} (hj : j < M) : (j:Time)*h+h ≤ M*h := by
    rw [← grid_next]
    gcongr
    omega
  have reg := regular_ae mk.1
  have h₁ : P.real (foundSet α N B h M l Λ r y u b g q) ≤ ∑ j ∈ Finset.range M, P.real (F j) := by
    refine le_trans (measureReal_mono ?_ (measure_ne_top _ _))
      (measureReal_biUnion_finset_le _ _)
    rintro ω ⟨j,hj,hω⟩
    exact Set.mem_iUnion₂.2 ⟨j,Finset.mem_range.2 hj,hω⟩
  have h₂ : ∑ j ∈ Finset.range M, P.real (W j) = P.real (⋃ j ∈ Finset.range M, W j) := by
    refine (measureReal_biUnion_finset₀ ?_ fun j hj => ?_).symm
    · intro j hj k hk hjk
      refine (measure_eq_zero_iff_ae_notMem).2 ?_
      filter_upwards [reg] with ω hω
      rintro ⟨⟨⟨A,i,h₁⟩,-⟩,⟨A',i',h₂⟩,-⟩
      rcases lt_or_gt_of_ne hjk with h|h
      · exact window_once hω hy h (Finset.mem_range.1 hk) _ _ h₁ h₂
      · exact window_once hω hy h (Finset.mem_range.1 hj) _ _ h₂ h₁
    · exact (read_three mk (-q:ℤ) (2*q+2) le_self_add (hle (Finset.mem_range.1 hj))
        fun U V R => NewIn y u b g U V R).nullMeasurableSet
  have h₃ : P.real (⋃ j ∈ Finset.range M, W j) ≤
      P.real {ω | netGain y u b g (packet (M*h) q (N ω) (B ω))} := by
    apply real_event_le
    filter_upwards [reg] with ω hω hx
    obtain ⟨j,hj,-,hj'⟩ := Set.mem_iUnion₂.1 hx
    change netGain y u b g (supplied _ _ _ _ _)
    rw [slice_append hω (B ω) (-q:ℤ) (2*q+2) (le_self_add (a:=(j:Time)*h) (b:=h))
      (hle (Finset.mem_range.1 hj))]
    exact hj'
  calc _ ≤ a*∑ j ∈ Finset.range M, P.real (F j) := mul_le_mul_of_nonneg_left h₁ ha
    _ = ∑ j ∈ Finset.range M, a*P.real (F j) := Finset.mul_sum _ _ _
    _ ≤ ∑ j ∈ Finset.range M, C*P.real (W j) :=
        Finset.sum_le_sum fun j hj => pay j (Finset.mem_range.1 hj)
    _ = C*P.real (⋃ j ∈ Finset.range M, W j) := by rw [← Finset.mul_sum,h₂]
    _ ≤ _ := mul_le_mul_of_nonneg_left h₃ hC

/-- A net gain is paid by the safe gain, without an exit. -/
lemma net_safe (mk : MarkedClocks α P N B) (hy : 1 ≤ y) (hg : 0 < g) (T : Time) (q : ℕ) :
    g*P.real {ω | netGain y u b g (packet T q (N ω) (B ω))} ≤
      (∫ ω, safeGain y u b T q (N ω) (B ω) ∂P) + g*P.real (someExit y u T N B q) := by
  obtain ⟨hi,hn⟩ := safe_properties mk T hy u b q
  refine price_indicator _ hi hn hg _ _ fun ω hw he => ?_
  have hg : ¬exits (runPair y u b) T q (N ω) (B ω) := fun hh => he ⟨b,hh⟩
  rw [safeGain,ite_eq_right hg,le_sub_iff_add_le,add_comm]
  exact hw

/-- `found_words` on the samples: the event at a price is found in all large packets. -/
lemma found_eventually (hn : good n) {b' : Bits} (hy : 1 ≤ y) (hl : 1 ≤ l)
    (hG : ∀ j < M, GoodWindow α h Λ r l ((M+2)*l) n b' (j*h)) (hx : sameInput n b' (M*h) y u)
    (hp : let X := lineScore n (marks b') 0 (initialWindow (M*h)) .output u -
        lineScore n (marks b') y (initialWindow (M*h)) .output u
      0 < b - X ∧ b - X ≤ g) :
    ∀ᶠ q : ℕ in atTop, ∃ j < M, FoundIn α h (-q:ℤ) (2*q+2) l Λ r y u b g
      (sliceWord (-q:ℤ) (2*q+2) n b' (j*h+h) (M*h))
      (sliceWord (-q:ℤ) (2*q+2) n b' (j*h) (j*h+h)) (sliceWord (-q:ℤ) (2*q+2) n b' 0 (j*h)) := by
  filter_upwards [(sharedInput.{0}.1 n hn (M*h) y hy).2,eventually_ge_atTop ((M+3)*l)]
    with q hq hq'
  obtain ⟨h₀,h₁,hs,-⟩ := hq b' u
  obtain ⟨t,ht⟩ := hx
  have ht' := (hs t).2 ht
  dsimp only at hp
  rw [← affine_height hn,← affine_height hn] at hp
  have hA : suffixHeight u (packet (M*h) q n b') 0 = flow realStep n (marks b') 0
      (fun j => u*(j:ℝ)) (M*h) 0 := h₀
  have hB : suffixHeight u (packet (M*h) q n b') y = flow realStep n (marks b') 0
      (fun j => u*(j:ℝ)) (M*h) y := h₁
  rw [← hA,← hB,Int.cast_zero,mul_zero] at hp
  exact found_words hn.1 hy hl hG hq' ht' (by linarith) (by linarith)

/-- `PaySum` from the share of regular words and the gain in one window. -/
theorem pay_sum_of (hH : HalfShare.{v}) (hW : WindowPay.{v}) : PaySum.{v} := by
  obtain ⟨Λ,C₁,hΛ,hC₁,hgood⟩ := good_prob.{v}
  obtain ⟨C₂,hC₂,hpay⟩ := hW
  refine ⟨payConstant Λ C₁ C₂,by unfold payConstant; linarith,?_⟩
  intro α hα s a r g l hs ha hg h₁ h₂ h₃ h₄ h₅ h₆ h₇ Ω _ P _ N B mk u hu
  obtain ⟨hl,hr,k₁,k₂,k₃,k₄,k₅,k₆,k₇,k₈,k₉⟩ :=
    pay_constants hΛ hC₁ hC₂ hα hs ha hg h₁ h₂ h₃ h₄ h₅ h₆ h₇
  have hM : 1 ≤ ⌈s⌉₊ := Nat.one_le_ceil_iff.2 (by linarith)
  have hM₁ := Nat.le_ceil s
  have hM₂ := (Nat.ceil_lt_add_one (show 0 ≤ s by linarith)).le
  have hw := Nat.le_ceil (2*g)
  generalize ⌈2*g⌉₊ = w at k₈ hw
  generalize ⌈s⌉₊ = M at *
  have M₀ : (0:ℝ) < M := by exact_mod_cast hM
  have hl₀ : (0:ℝ) < l := by exact_mod_cast (by omega : 0 < l)
  obtain ⟨h,hh⟩ : ∃ h : Time, h = lattice α s/M := ⟨_,rfl⟩
  have hT : lattice α s = M*h := by
    rw [hh,mul_div_cancel₀]
    exact_mod_cast M₀.ne'
  have hαh : (α:ℝ)*h = s/M := by
    rw [hh,NNReal.coe_div,lattice,Real.coe_toNNReal _ (by positivity),NNReal.coe_natCast]
    field_simp
  have a₁ : 1/2 ≤ (α:ℝ)*h := by
    rw [hαh,le_div_iff₀ M₀]
    linarith
  have a₂ : (α:ℝ)*h ≤ 1 := by
    rw [hαh,div_le_iff₀ M₀]
    linarith
  rw [hT]
  refine ⟨goodEvent α h Λ r l M N B,hgood α Ω P N B mk h l M r hM a₁ a₂ k₁ k₂,?_⟩
  intro j hj i
  have hy : (1:ℤ) ≤ j := by exact_mod_cast hj
  unfold widePrice
  generalize (i:ℝ)*g = b
  have g₀ : 0 < g := by linarith
  have hK : 0 < 24*C₂*(l:ℝ)^3 := by positivity
  have packet_pay (q : ℕ) :
      a*g/(24*C₂*(l:ℝ)^3)*P.real (foundSet α N B h M l Λ r j u b g q) ≤
        (∫ ω, safeGain j u b (M*h) q (N ω) (B ω) ∂P) + g*P.real (someExit j u (M*h) N B q) := by
    have f := found_net (l:=l) (Λ:=Λ) (r:=r) (u:=u) (b:=b) (M:=M) (h:=h) (g:=g) mk hy
      (a:=a) (C:=24*C₂*(l:ℝ)^3) hK.le ha.le q fun k hk => by
        have hst : (k:Time)*h ≤ k*h+h := le_self_add
        have htT : (k:Time)*h+h ≤ M*h := by
          rw [← grid_next]
          gcongr
          omega
        have ht : (k:Time)*h+h-k*h = h := add_tsub_cancel_left _ _
        have p₁ := hH α Ω P N B mk (-q:ℤ) (2*q+2) (k*h) (k*h+h) (M*h) hst htT l Λ r g hl hΛ hr
          (by rw [ht]; exact a₁) k₉ j u b hy hu
        have p₂ := hpay α Ω P N B mk (-q:ℤ) (2*q+2) (k*h) (k*h+h) (M*h) hst htT l w a Λ r
          (1/(12*(α:ℝ))) g hl ha k₃ hΛ g₀ hw k₄ k₅ k₆ k₇ k₈ j u b hy hu
        dsimp only at p₁ p₂
        rw [ht] at p₁
        rw [show (α:ℝ)*(a*(1/(12*(α:ℝ)))) = a/12 by field_simp] at p₂
        have p₃ := mul_le_mul_of_nonneg_left p₁ ha.le
        linarith
    refine le_trans ?_ (net_safe mk hy g₀ (M*h) q)
    rw [div_mul_eq_mul_div,div_le_iff₀ hK]
    have := mul_le_mul_of_nonneg_left f g₀.le
    linarith
  have hlim := (safe_limit mk (M*h) hy u b).add ((exit_prob mk (M*h) j u).const_mul g)
  rw [mul_zero,add_zero] at hlim
  have main := payment_limit (A:={ω | sameInput (N ω) (B ω) (M*h) j u ∧
      ω ∈ goodEvent α h Λ r l M N B ∧ 0 < b - diffScore N B (M*h) j u ω ∧
      b - diffScore N B (M*h) j u ω ≤ g}) (by positivity) hlim (by
    filter_upwards [(depth_and_good mk.1).2] with ω hn
    rintro ⟨x₁,x₂,x₃,x₄⟩
    exact found_eventually hn hy (by omega) x₂ x₁ ⟨x₃,x₄⟩) packet_pay
  refine le_trans (mul_le_mul_of_nonneg_right ?_ measureReal_nonneg) main
  refine div_le_div_of_nonneg_left (by positivity) hK ?_
  gcongr
  unfold payConstant
  linarith

end TetrominoDeposition.Mix
