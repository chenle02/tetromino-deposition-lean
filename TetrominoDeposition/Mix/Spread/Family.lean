/-
Le Chen. L:mix-a52 with constants common to all fractions, unit C10 of plan (c). The estimates
at one size M, from the panels, the tests and the ordinary near maximizers. Ported from
`Shells/Diameter` (the modules `Assemble*`, `Choice`, `AtCut`, `Mesh*` and `Family`) with the
units of space and of cost apart. Book, Chapter 19.
-/
module

public import TetrominoDeposition.Mix.Spread.Tests
public import TetrominoDeposition.Shells.Diameter.Family

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Mix.Spread

open Cell (AxisZ)
open Shells Shells.Diameter
open Shells.Variables (Scales)

universe u

section

def assemble (S : Spans) (v a M s d J K u : ℝ) (c : Layer) : Frame :=
  ⟨S,v,a,s*M,s,c,u,panelLength M d s,numPanels M d,K,radius S M d s,
    M^d*S.W s,M^(eta S.E d),M^(J+4)⟩

private lemma faces {a b : ℝ} {c : Layer} (ha : a ≤ time c) (hb : time c ≤ b) :
    c ∈ Icc (before a) (after b) := by
  constructor
  · rcases ha.eq_or_lt with h|h
    · exact Prod.Lex.le_iff.mpr (.inr ⟨h,show (0:Fin 3) ≤ (ofLex c).2 by omega⟩)
    · exact Prod.Lex.le_iff.mpr (.inl h)
  · rcases hb.eq_or_lt with h|h
    · exact Prod.Lex.le_iff.mpr (.inr ⟨h,show (ofLex c).2 ≤ (2:Fin 3) by omega⟩)
    · exact Prod.Lex.le_iff.mpr (.inl h)

lemma assemble_window {a T p : ℝ} {c : Layer} (hc : c ∈ Icc (before a) (after (a+T)))
    (hp : 0 ≤ p) (h : p ≤ T/2) :
    ∃ u, a ≤ u ∧ u+p ≤ a+T ∧ c ∈ Icc (before u) (after (u+p)) := by
  have ha : a ≤ time c := Prod.Lex.monotone_fst _ _ hc.1
  have hb : time c ≤ a+T := Prod.Lex.monotone_fst _ _ hc.2
  by_cases he : time c + p ≤ a+T
  · exact ⟨time c,ha,he,faces le_rfl (le_add_of_nonneg_right hp)⟩
  · exact ⟨time c - p,by linarith,by linarith,faces (by linarith) (by linarith)⟩

variable {Ω : Type*} [MeasurableSpace Ω] {M s d J Z : ℝ}

lemma assemble_ready (D : Data Ω) (hM : 3 ≤ M) (hs : D.S.t₀ ≤ s)
    (hd : d ∈ Ioo (0:ℝ) (min D.S.E.a (1/4))) (hJ : 1 ≤ J) (hZ : 1 ≤ Z)
    (hP : PowerBounds D.S M d s Z) (a K : ℝ) (c : Layer)
    (hc : c ∈ Icc (before a) (after (a+s*M))) (hl : IsLayer none c) :
    ∃ u, (assemble D.S D.v a M s d J K u c).Ready := by
  have hs' := D.good.t₀_pos.trans_le hs
  have ht := hs'.trans_le hP.long
  have hW := power_width_pos D.good ht
  obtain ⟨u,hleft,hright,hcut⟩ := assemble_window hc
    (mul_nonneg (Nat.cast_nonneg _) ht.le) hP.span
  refine ⟨u,hs',hP.long,hP.one,D.good.pos s hs',hW,?_,hP.small,hP.slack,
    hP.range_le,hP.cost_le,hleft,hright,hcut,hl,?_⟩
  · have hz : 2 ≤ 2*Z := by linarith
    exact (mul_le_mul_of_nonneg_right hz hW.le).trans hP.wide
  · have hm : 1 ≤ M := by linarith
    have he : d ≤ J+4 := by linarith only [hJ,hd.2.trans_le (min_le_right _ _)]
    exact (Real.one_le_rpow hm hd.1.le).trans (Real.rpow_le_rpow_of_exponent_le hm he)

end

section

variable {Ω : Type*} [MeasurableSpace Ω] {M s d J Z H : ℝ}

private lemma budget {e : ℝ} (hM : 3 ≤ M) (hJ : 1 ≤ J) (he : e < 1) :
    (M^J + M^e)*M ≤ M^(J+4)-1 := by
  have hm : 1 ≤ M := by linarith
  have hm' := zero_lt_one.trans_le hm
  have hu := Real.one_le_rpow hm (by linarith : 0 ≤ J+1)
  have h₁ := hM.trans (Real.self_le_rpow_of_one_le hm (by norm_num : (1:ℝ) ≤ 3))
  have h₂ := mul_le_mul_of_nonneg_left h₁ (zero_le_one.trans hu)
  rw [← Real.rpow_add hm',show J+1+3 = J+4 by linarith] at h₂
  rw [Real.rpow_add_one hm'.ne'] at hu h₂
  have h₃ := Real.rpow_le_rpow_of_exponent_le hm (he.le.trans hJ)
  linarith only [hu,h₂,mul_le_mul_of_nonneg_right h₃ hm'.le]

private lemma priced_start {n : ℕ} {l : Layout n} {r : Fin n → ℝ} {q : History}
    {P : History → Prop} {A U y : ℝ} (hfit : l.fits A U) (hU : U ≤ A)
    (hq : Scores P (l.price r) q y) : |(q.start:ℝ)| ≤ A := by
  obtain ⟨_,i,hi,_⟩ := scores_iff.mp hq
  cases l with
  | free site =>
    change site i = q.start at hi
    rw [← hi]
    exact hfit i
  | pairs ends =>
    change ends i = (q.start,q.finish) at hi
    have h := (hfit i).1.trans hU
    rw [hi] at h
    exact h

lemma assemble_start (D : Data Ω) (hM : 3 ≤ M) (hs : D.S.t₀ ≤ s)
    (hd : d ∈ Ioo (0:ℝ) (min D.S.E.a (1/4))) (hJ : 1 ≤ J)
    (hP : PowerBounds D.S M d s Z) (hH : H ≤ M^J) {n : ℕ} {l : Layout n}
    (hfit : l.fits (M^J * D.W (s*M)) (H*D.W (s*M))) {a K u : ℝ} {c : Layer}
    (r : Fin n → ℝ) :
    let F := assemble D.S D.v a M s d J K u c
    ∀ X q y, Scores (slab F.a F.T X) (l.price r) q y →
      |(q.start:ℝ)| + F.L*F.S.W F.T ≤ (F.G-1)*F.W := by
  intro F X q y hq
  have hm : 0 < M := by linarith
  have hs' := D.good.t₀_pos.trans_le hs
  have hT := le_mul_of_one_le_right hs'.le (by linarith : 1 ≤ M)
  have hW := power_width_pos D.good (hs'.trans_le hT)
  have hq' := priced_start hfit (mul_le_mul_of_nonneg_right hH hW.le) hq
  have hw := power_width_linear D.good hs hT
  rw [mul_div_cancel_left₀ _ hs'.ne'] at hw
  have hw' := hw.trans (mul_le_mul_of_nonneg_left
    (power_width_mono D.good hs' hP.long) hm.le)
  have hb := budget hM hJ (power_pos D.good.exps hd).2.2.2.2
  have hp := add_nonneg (Real.rpow_nonneg hm.le J) (Real.rpow_nonneg hm.le (eta D.S.E d))
  calc
    _ ≤ (M^J + M^(eta D.S.E d))*D.W (s*M) := by
      rw [add_mul]
      exact add_le_add hq' le_rfl
    _ ≤ (M^J + M^(eta D.S.E d))*(M*D.W (panelLength M d s)) := mul_le_mul_of_nonneg_left hw' hp
    _ ≤ _ := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hb (power_width_pos D.good (hs'.trans_le hP.long)).le

end

/-- The constants of the panels and of the gain, chosen before the diagram, the interval, the
prices and the layer. K bounds the usable panels, Z is the radius of a test and p its
probability. -/
structure Choice where
  K : ℝ
  Z : ℝ
  p : ℝ
  C : ℝ
  N : ℕ
  Z_ge : 1 ≤ Z
  p_pos : 0 < p
  N_pos : 0 < N
  sep : 2*Z < (N:ℝ)

section

variable {Ω : Type u} [MeasurableSpace Ω] {n : ℕ}

/-- The tests and the panels of all frames in the window [a, a + T], from the panel length t₁ on. -/
def Supplied (D : Data Ω) (C : Choice) (t₁ a T : ℝ) : Prop :=
  ∀ F : Frame, F.S = D.S → F.v = D.v → F.K = C.K → t₁ ≤ F.t → a ≤ F.u → F.u+F.m*F.t ≤ a+T →
    Frame.Tests D F C.Z C.p ∧ Frame.Rare D F C.C

/-- Both alternatives at one deterministic cut. -/
def CutEvent (S : Spans) (a s M d : ℝ) (c : Layer) (l : Layout n) (r : Fin n → ℝ)
    (floor : Option ℝ) :=
  match floor with
  | some z => Hits a (s*M) (S.B s) l (r,z)
  | none => WideAt a (s*M) (S.B s) (M^d*S.W s) c l r

def Uncontrolled (S : Spans) (v a s M d : ℝ) (l : Layout n) (r : Fin n → ℝ)
    (X : AxisZ) :=
  ∃ q, Contender (slab a (s*M) X) (l.price r) (S.B s) q ∧ ¬ RangeCost S v s (M^(eta S.E d)) q

/-- The size M is large for the exponents, the constants and the radius of the starts. It does not
involve the diagram. -/
structure Large (E : Scales) (C : Choice) (M d J : ℝ) : Prop where
  power : PowerReady E M d C.Z
  allow : Allow M J d (cutExponent E d) C.C C.N
  mesh : MeshReady E M d

lemma Large.positive {E : Scales} {C : Choice} {M d J : ℝ} (h : Large E C M d J) : 0 < M := by
  linarith only [h.allow.base]

lemma large_eventually {E : Scales} {w : ℝ → ℝ} (hE : E.Physical w) (C : Choice) {d J : ℝ}
    (hd : d ∈ Ioo (0:ℝ) (min E.a (1/4))) (hJ : 1 ≤ J) :
    ∀ᶠ M : ℝ in atTop, Large E C M d J := by
  filter_upwards [power_ready hE hd C.Z,
    allow_eventually C.C hJ hd.1 (power_pos hE hd).2.1 C.N_pos,mesh_ready hE hd] with M h₁ h₂ h₃
  exact ⟨h₁,h₂,h₃⟩

end

section

variable {Ω : Type u} [MeasurableSpace Ω] (D : Data Ω)
  {M s d J H a t₁ : ℝ} {n : ℕ} {l : Layout n} {c : Layer} {C : Choice}

/-- One deterministic layer. -/
lemma at_cut (hd : d ∈ Ioo (0:ℝ) (min D.S.E.a (1/4))) (hJ : 1 ≤ J) (hM : Large D.S.E C M d J)
    (hs : D.S.t₀ ≤ s) (ht₁ : t₁ ≤ s) (hH : H ≤ M^J) (hsup : Supplied D C t₁ a (s*M))
    (hc : c ∈ Icc (before a) (after (a+s*M)))
    (hl : IsLayer none c) (hfit : l.fits (M^J * D.W (s*M)) (H*D.W (s*M)))
    (r : Fin n → ℝ) (floor : Option ℝ)
    (ho : D.law.real {ω | Uncontrolled D.S D.v a s M d l r (D.read ω)} ≤ M^(-loss J)) :
    D.law.real {ω | CutEvent D.S a s M d c l r floor (D.read ω)} ≤
      (1+24/C.p)*M^(-cutExponent D.S.E d) := by
  obtain ⟨_,he,he',_⟩ := power_pos D.good.exps hd
  have hP := power_bounds D.good hd C.Z_ge hM.power hs
  obtain ⟨u,hF⟩ := assemble_ready D hM.allow.base hs hd hJ C.Z_ge hP a C.K c hc hl
  let F := assemble D.S D.v a M s d J C.K u c
  obtain ⟨htest,hr⟩ := hsup F rfl rfl rfl (ht₁.trans hP.long) hF.left hF.right
  have hstart := assemble_start D hM.allow.base hs hd hJ hP hH hfit
    (a := a) (K := C.K) (u := u) (c := c) r
  have hm : (0:ℝ) < F.m := Nat.cast_pos.mpr hF.one
  have hp := mul_pos hm (Real.rpow_pos_of_pos hM.positive (-cutExponent D.S.E d))
  have hscore := Frame.finite_bound D hF htest hP.wide C.p_pos C.N_pos
    C.sep l r floor hstart hp
  have hb := Frame.bad_le D (f := l.price r) hr ho
  exact hscore.trans (Frame.paid hF hJ C.N_pos he he' hM.allow C.p_pos rfl hP.large
    hP.count hP.tail measureReal_nonneg hb)

lemma start_layer (a : ℝ) {T : ℝ} (hT : 0 < T) :
    before a ∈ Icc (before a) (after (a+T)) :=
  ⟨le_rfl,Prod.Lex.le_iff.mpr (.inl (lt_add_of_pos_right a hT))⟩

end

section

variable {S : Spans} {v s A a T L b w W : ℝ} {n N : ℕ}
  {X : AxisZ} {l : Layout n} {r : Fin n → ℝ}

lemma mesh_transfer (hN : 1 ≤ N) (hL : 0 < L) (hT : N*L = T) (hs : s ≤ L)
    (hw : w + 2*(A*S.W L) ≤ W)
    (h : ∀ p, Contender (slab a T X) (l.price r) b p → RangeCost S v s A p)
    (he : Wide a T b W l r X) :
    ∃ j < N, WideAt a T b w (meshLeft a L j) l r X ∨ WideAt a T b w (meshRight a L j) l r X := by
  obtain ⟨c,p,q,hp,hq,hpc,hqc,hd⟩ := he
  obtain ⟨j,hj,hc⟩ := mesh_cover hN hT ((slab_on (contender_slab hp)).mp hpc).2
  obtain ⟨hl,hg,hu⟩ := mesh_faces a hL hT hj
  have move (z : History) (hz : Contender (slab a T X) (l.price r) b z) (hzc : z.On none c)
      (f : Layer) (hf : IsLayer none f) (hf' : f ∈ Icc (meshLeft a L j) (meshRight a L j)) :
      z.On none f ∧ |(z.site c:ℝ) - z.site f| ≤ A*S.W L := by
    have ho := (slab_on (contender_slab hz) (c := f)).mpr ⟨hf,hl.trans hf'.1,hf'.2.trans hu⟩
    have h₁ : z.On none (meshLeft a L j) :=
      (slab_on (contender_slab hz)).mpr ⟨.inl rfl,hl,hg.trans hu⟩
    have h₂ : z.On none (meshRight a L j) :=
      (slab_on (contender_slab hz)).mpr ⟨.inr (.inl rfl),hl.trans hg,hu⟩
    have hb := h z hz _ _ h₁ h₂ hg
    rw [mesh_span] at hb
    exact ⟨ho,(hb hs).2 c f hzc ho hc hf'⟩
  have lift (f : Layer) (hf : IsLayer none f) (hf' : f ∈ Icc (meshLeft a L j) (meshRight a L j)) :
      WideAt a T b w f l r X := by
    obtain ⟨h₁,hu₁⟩ := move p hp hpc f hf hf'
    obtain ⟨h₂,hu₂⟩ := move q hq hqc f hf hf'
    refine ⟨p,q,hp,hq,h₁,h₂,?_⟩
    rw [abs_sub_comm] at hu₂
    linarith only [hw,hd,hu₁,hu₂,abs_sub_le (p.site c:ℝ) (p.site f) (q.site c),
      abs_sub_le (p.site f:ℝ) (q.site f) (q.site c)]
  refine ⟨j,hj,?_⟩
  by_cases he : c = meshRight a L j
  · exact .inr (lift _ (.inr (.inl rfl)) ⟨hg,le_rfl⟩)
  · exact .inl (lift _ (.inl rfl) ⟨le_rfl,hg⟩)

end

section

namespace Data

variable {Ω : Type*} [MeasurableSpace Ω] (D : Data Ω)

lemma mesh {d C : ℝ} (hd : d ∈ Ioo (0:ℝ) (min D.S.E.a (1/4))) (hC : 1 ≤ C)
    {M : ℝ} (hr : MeshReady D.S.E M d) : ∀ s : ℝ, D.S.t₀ ≤ s → ∀ a : ℝ, ∀ n : ℕ,
      ∀ l : Layout n, ∀ r : Fin n → ℝ,
      D.law.real {ω | ∃ p, Contender (slab a (s*M) (D.read ω)) (l.price r) (D.B s) p ∧
        ¬ RangeCost D.S D.v s (M^(eta D.S.E d)) p} ≤ M^(-1:ℝ) →
      (∀ c ∈ Icc (before a) (after (a+s*M)), IsLayer none c →
        D.law.real {ω | WideAt a (s*M) (D.B s) (M^d*D.W s) c l r (D.read ω)} ≤
          C*M^(-cutExponent D.S.E d)) →
      D.law.real {ω | Wide a (s*M) (D.B s)
        (M^(-meshExponent D.S.E d)*D.W (s*M)) l r (D.read ω)} ≤
        (1+4*C)*M^(-meshExponent D.S.E d) := by
  intro s hs a n l r hb hu
  obtain ⟨L,hl,hT,hw⟩ := mesh_scale hr D.good hd hs
  have hL := D.good.t₀_pos.trans_le (hs.trans hl)
  have hn := (hr.count D.good.exps hd).1
  let N := meshCount D.S.E M d
  let B := {ω | ∃ p, Contender (slab a (s*M) (D.read ω)) (l.price r) (D.B s) p ∧
    ¬ RangeCost D.S D.v s (M^(eta D.S.E d)) p}
  let E := fun c => {ω | WideAt a (s*M) (D.B s) (M^d*D.W s) c l r (D.read ω)}
  let F := fun j => E (meshLeft a L j) ∪ E (meshRight a L j)
  have hf : ∀ j ∈ Finset.range N, D.law.real (F j) ≤ 2*(C*M^(-cutExponent D.S.E d)) := by
    intro j hj
    obtain ⟨hl,hg,hu'⟩ := mesh_faces a hL hT (Finset.mem_range.mp hj)
    rw [two_mul]
    exact (measureReal_union_le _ _).trans (add_le_add
      (hu _ ⟨hl,hg.trans hu'⟩ (.inl rfl)) (hu _ ⟨hl.trans hg,hu'⟩ (.inr (.inl rfl))))
  refine le_trans (b := D.law.real (B ∪ ⋃ j ∈ Finset.range N, F j)) (measureReal_mono ?_) ?_
  · intro ω he
    by_cases h : ω ∈ B
    · exact .inl h
    · have hh (p : History) (hp : Contender (slab a (s*M) (D.read ω)) (l.price r) (D.B s) p) :
          RangeCost D.S D.v s (M^(eta D.S.E d)) p :=
        Classical.byContradiction fun hg => h ⟨p,hp,hg⟩
      obtain ⟨j,hj,he'⟩ := mesh_transfer hn hL hT hl hw hh he
      exact .inr (mem_iUnion₂.mpr ⟨j,Finset.mem_range.mpr hj,he'⟩)
  · refine (measureReal_union_le _ _).trans ((add_le_add hb ?_).trans (hr.loss D.good.exps hd hC))
    refine (measureReal_biUnion_finset_le (Finset.range N) F).trans
      ((Finset.sum_le_sum hf).trans_eq ?_)
    rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]

end Data

end

section

variable {Ω : Type u} [MeasurableSpace Ω] (D : Data Ω)
  {M s d J H a t₁ : ℝ} {n : ℕ} {l : Layout n} {C : Choice}

/-- **The three estimates at one size M**, for one list. The constant 5 + 96 / p is the same for all
diagrams. -/
theorem family (hd : d ∈ Ioo (0:ℝ) (min D.S.E.a (1/4))) (hJ : 1 ≤ J) (hM : Large D.S.E C M d J)
    (hs : D.S.t₀ ≤ s) (ht₁ : t₁ ≤ s) (hH : H ≤ M^J) (hsup : Supplied D C t₁ a (s*M))
    (hfit : l.fits (M^J * D.W (s*M)) (H*D.W (s*M)))
    (hc : ∀ r, D.law.real {ω | Uncontrolled D.S D.v a s M d l r (D.read ω)} ≤ M^(-loss J)) :
    let A := 1+4*(1+24/C.p)
    Uniform D.μ (A*M^(-meshExponent D.S.E d)) (Hits a (s*M) (D.S.B s) l) ∧
    Uniform D.μ (A*M^(-meshExponent D.S.E d))
      (Wide a (s*M) (D.S.B s) (M^(-meshExponent D.S.E d)*D.S.W (s*M)) l) ∧
    ∀ c ∈ Icc (before a) (after (a+s*M)), IsLayer none c →
      Uniform D.μ (A*M^(-cutExponent D.S.E d))
        (WideAt a (s*M) (D.S.B s) (M^d*D.S.W s) c l) := by
  intro A'
  let A := 1+24/C.p
  have hp := C.p_pos
  have hA : 1 ≤ A := le_add_of_nonneg_right (by positivity)
  have hA₀ := zero_lt_one.trans_le hA
  have hA' : A ≤ A' := by change A ≤ 1+4*A; linarith only [hA]
  have hl := loss_ge hJ
  have hM₁ : 1 ≤ M := by linarith only [hM.allow.base]
  have ht := mul_pos (D.good.t₀_pos.trans_le hs) hM.positive
  have hcut (c : Layer) (h₁ : c ∈ Icc (before a) (after (a+s*M))) (h₂ : IsLayer none c)
      (r : Fin n → ℝ) :
      D.law.real {ω | WideAt a (s*M) (D.B s) (M^d*D.W s) c l r (D.read ω)} ≤
        A*M^(-cutExponent D.S.E d) :=
    at_cut D hd hJ hM hs ht₁ hH hsup h₁ h₂ hfit r none (hc r)
  have hw := Real.rpow_le_rpow_of_exponent_le hM₁ (neg_le_neg (mesh_pos D.good.exps hd).2)
  have hpos (e : ℝ) := mul_nonneg (hA₀.le.trans hA') (Real.rpow_nonneg hM.positive.le e)
  refine ⟨D.uniform (hits_joint _ _ _ _) (hpos _) ?_,
    D.uniform (wide_joint _ _ _ _ _) (hpos _) ?_,?_⟩
  · rintro ⟨r,z⟩
    exact (at_cut D hd hJ hM hs ht₁ hH hsup (start_layer a ht) (.inl rfl) hfit r (some z)
      (hc r)).trans (mul_le_mul hA' hw (Real.rpow_nonneg hM.positive.le _) (hA₀.le.trans hA'))
  · intro r
    exact D.mesh hd hA hM.mesh s hs a n l r
      ((hc r).trans (Real.rpow_le_rpow_of_exponent_le hM₁ (neg_le_neg hl)))
      (fun c h₁ h₂ => hcut c h₁ h₂ r)
  · intro c h₁ h₂
    exact D.uniform (wide_at_joint _ _ _ _ _ _) (hpos _) fun r =>
      (hcut c h₁ h₂ r).trans (mul_le_mul_of_nonneg_right hA' (Real.rpow_nonneg hM.positive.le _))

end

end TetrominoDeposition.Mix.Spread
