/-
Le Chen. L:mix-a71: one added launch: its price, its return and its cost
estimates, for one fraction. Book, Chapter 19.
-/
module

public import TetrominoDeposition.Mix.Strip.Cost
public import TetrominoDeposition.Shells.Lines.Single
public import TetrominoDeposition.Shells.Lines.Counted

@[expose] public section
noncomputable section

open MeasureTheory Set Filter

namespace TetrominoDeposition.Mix.Strip

open Cell (AxisZ Tag)
open Shells Shells.Lines
open Diameter (splice_before_lt_after)

variable {κ : Const}

open Diameter (Region)
open Insertion
open Common (ask QuietEnds)

universe u

/-- The cost bounds of one fraction on its clocks, for all slabs that are not too short. -/
def CostsOn (U : Units κ) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (f : Ω → AxisZ)
    (C : ℝ) (ν : ℕ) : Prop :=
  ∀ T : ℝ, κ.t₀ ≤ U.α*T → ∀ a y u : ℝ, 1 ≤ u →
    ∃ A : Set AxisZ, MeasurableSet A ∧ (Region.mk a (a+T) univ).Local (fun X => X ∈ A) ∧
      P.real {ω | f ω ∉ A} ≤ C*Real.exp (-u) ∧
      ∀ X, RegularAxis X → (∀ z, ¬ Launch X a z ∧ ¬ Launch X (a+T) z) → X ∈ A →
        U.Comparison (1/8) C ν a T y u X

/-- The inputs of one fraction. The numbers C, ν, p, R and t₁ will be common to all fractions. The
gain joins the sites near y in a slab at a cost of at most -b, inside R units of width. -/
structure System (U : Units κ) {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω)
    (f : Ω → AxisZ) (C : ℝ) (ν : ℕ) (p R t₁ : ℝ) : Prop where
  meas : Measurable f
  quiet : ∀ a, ∀ᵐ ω ∂P, RegularAxis (f ω) ∧ ∀ z, ¬ Launch (f ω) a z
  clocks : Diameter.ClockLaw (P.map f)
  costs : CostsOn U P f C ν
  gain : ∀ t : ℝ, t₁ ≤ U.α*t → ∀ (a : ℝ) (y : ℤ), ∃ E,
    Reads (Diameter.Gain U.S U.v a t y 1 U.d⁻¹ R) E ∧
      (Region.mk a (a+t) univ).Local (fun Y => Y ∈ E) ∧ p ≤ (P.map f).real E
  rules : ∃ (read : Reader) (k : Request → Rule), Extraction read ∧
    (∀ b : Band, 0 < b.span → ∀ o : Origin,
      (P.map f).map (read b o) = localLaw (P.map f) read b) ∧
    ∀ (I : Type) [Fintype I] (r : I → Request),
      (∀ i, Admissible (P.map f) read (r i)) → FiniteChanges.{u} P f (P.map f) read k r

/-- One event for finitely many slabs [b i, b i+T i] in the strip and centres y i. -/
theorem slab_inputs {U : Units κ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f : Ω → AxisZ} {C : ℝ} {ν : ℕ}
    (h : CostsOn U P f C ν)
    {ι : Type*} [Fintype ι] (b T y : ι → ℝ) {lo hi u : ℝ} (hT : ∀ i, κ.t₀ ≤ U.α*T i) (hu : 1 ≤ u)
    (hlo : ∀ i, lo ≤ b i) (hhi : ∀ i, b i+T i ≤ hi) :
    ∃ A : Set AxisZ, MeasurableSet A ∧ (Region.mk lo hi univ).Local (fun X => X ∈ A) ∧
      P.real {ω | f ω ∉ A} ≤ Fintype.card ι*(C*Real.exp (-u)) ∧
      ∀ X, RegularAxis X → (∀ i, ∀ z, ¬ Launch X (b i) z ∧ ¬ Launch X (b i+T i) z) → X ∈ A →
        ∀ i, U.Comparison (1/8) C ν (b i) (T i) (y i) u X := by
  choose A hA hl hp hc using fun i => h (T i) (hT i) (b i) (y i) u hu
  refine ⟨⋂ i, A i,MeasurableSet.iInter hA,?_,?_,fun X hx hq hX i =>
    hc i X hx (hq i) (mem_iInter.mp hX i)⟩
  · intro X Y hx hy he
    simp only [mem_iInter,eq_iff_iff]
    exact forall_congr' fun i => Iff.of_eq
      (local_mono (R := Region.mk lo hi univ) (hl i) (hlo i) (hhi i) subset_rfl X Y hx hy he)
  · have hs : {ω | f ω ∉ ⋂ i, A i} = ⋃ i, {ω | f ω ∉ A i} := by
      ext ω; simp
    rw [hs]
    calc P.real (⋃ i, {ω | f ω ∉ A i}) ≤ ∑ i, P.real {ω | f ω ∉ A i} :=
          measureReal_iUnion_fintype_le _
      _ ≤ ∑ _i : ι, C*Real.exp (-u) := Finset.sum_le_sum fun i _ => hp i
      _ = _ := by simp

/-- All old estimates of the strip, for the slabs of whole panels and all centres. -/
theorem old_event {U : Units κ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f : Ω → AxisZ} {C s : ℝ} {ν : ℕ} (h : CostsOn U P f C ν)
    (hs : κ.t₀ ≤ U.α*s) (K m : ℕ) (a : ℝ) {u : ℝ} (hu : 1 ≤ u) :
    ∃ O : Set AxisZ, MeasurableSet O ∧ (Region.mk a (a+K*s) univ).Local (fun X => X ∈ O) ∧
      P.real {ω | f ω ∉ O} ≤
        Fintype.card (Fin K × Fin K × Fin (2*m+1))*(C*Real.exp (-u)) ∧
      ∀ X, RegularAxis X → (∀ n ≤ K, ∀ z, ¬ Launch X (a+n*s) z) → X ∈ O →
        ∀ m' j : ℕ, m'+j < K → ∀ c : Fin (2*m+1),
          U.Comparison (1/8) C ν (a+m'*s) (((j:ℝ)+1)*s) (U.S.W s*(((c:ℕ):ℝ)-m)) u X := by
  have hs₀ : 0 < s := U.pos_of_ge hs
  let j' : Fin K × Fin K × Fin (2*m+1) → ℕ := fun i => if (i.1:ℕ)+i.2.1 < K then i.2.1 else 0
  have hj' i : (i.1:ℕ)+j' i < K := by
    by_cases hi : (i.1:ℕ)+i.2.1 < K
    · simp [j',hi]
    · simp [j',hi]
  have hface i : a+((i.1:ℕ):ℝ)*s+((j' i:ℝ)+1)*s = a+(((i.1:ℕ)+j' i+1:ℕ):ℝ)*s := by
    push_cast; ring
  obtain ⟨O,hO,hl,hp,hc⟩ := slab_inputs h (fun i : Fin K × Fin K × Fin (2*m+1) => a+((i.1:ℕ):ℝ)*s)
    (fun i => ((j' i:ℝ)+1)*s) (fun i => U.S.W s*(((i.2.2:ℕ):ℝ)-m)) (lo := a) (hi := a+K*s)
    (fun i => hs.trans (mul_le_mul_of_nonneg_left
      (le_mul_of_one_le_left hs₀.le (by linarith [(j' i).cast_nonneg (α := ℝ)])) U.α_pos.le))
    hu (fun i => by have : 0 ≤ ((i.1:ℕ):ℝ)*s := by positivity
                    linarith)
    (fun i => by
      rw [hface]
      have : (((i.1:ℕ)+j' i+1:ℕ):ℝ) ≤ K := by exact_mod_cast hj' i
      have := mul_le_mul_of_nonneg_right this hs₀.le
      linarith)
  refine ⟨O,hO,hl,hp,fun X hx hq hX m' j hm c => ?_⟩
  have := hc X hx (fun i z => ⟨hq _ i.1.isLt.le z,by rw [hface]; exact hq _ (hj' i) z⟩) hX
    (⟨m',by omega⟩,⟨j,by omega⟩,c)
  simpa [j',hm] using this

/-- Returns in successive pieces add up. -/
theorem turns_join {U : Units κ} {X : AxisZ} {u s R : ℝ} {k : ℕ} {i : ℤ} (h : Cutting X)
    (hk : 1 ≤ k) (hg : ∀ j < k, Diameter.Gain U.S U.v (u+(j:ℕ)*s) s i 1 U.d⁻¹ R X) :
    Return U.v u (k*s) (R*U.S.W s) (k*U.b s) i X := by
  have hi : i ∈ siteWindow (i:ℝ) (1*U.S.W s) := by
    change |(i:ℝ)-i| ≤ _
    simpa using (U.W_pos s).le
  have hb : U.d⁻¹*U.S.B s = U.b s := inv_mul_eq_div _ _
  induction k, hk using Nat.le_induction with
  | base => simpa [Return,hb] using hg 0 (by decide) i hi i hi
  | succ k _ ih =>
    obtain ⟨p,hp,hs,hf,hp',hv⟩ := ih fun j hj => hg j (Nat.lt_succ_of_lt hj)
    obtain ⟨q,hq,hs',hf',hq',hv'⟩ := hg k (Nat.lt_succ_self _) i hi i hi
    have he := hf.trans hs'.symm
    obtain ⟨hr,hr'⟩ := Diameter.splice_two h hp hq he
    refine ⟨p.join q,?_,hs,hr'.trans hf',Interior.cyl_join h hp hq he hp' hq',?_⟩
    · unfold Diameter.panel
      rw [Nat.cast_succ,add_mul,one_mul,← add_assoc]
      exact hr
    · rw [hb] at hv'
      rw [Shells.Interior.Pack.join_cost (hp.2.2.trans hq.2.1.symm),Nat.cast_succ]
      linarith only [hv,hv']

/-- The rate of the price of a return. -/
def rate (p : ℝ) : ℝ := 5*(|Real.log p|+1)

lemma rate_pos (p : ℝ) : 0 < rate p := by unfold rate; positivity

/-- One radius and one rate serve every level H, with the age threshold after H. -/
theorem level_at {U : Units κ} {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {f : Ω → AxisZ} {C p R t₁ : ℝ} {ν : ℕ}
    (hS : System U P f C ν p R t₁) (cut : ∀ X, RegularAxis X → Cutting X) (hp : 0 < p)
    (hR : 0 < R) {H s : ℝ} (hH : 1 ≤ H)
    (hs : max t₁ κ.t₀*(4*(⌈4*H^2⌉₊:ℝ)) ≤ U.α*s) (u : ℝ) (i : ℤ) :
    ∃ F : Set AxisZ, MeasurableSet F ∧ Real.exp (-rate p*H^2) ≤ (P.map f).real F ∧
      ∀ X, RegularAxis X → X ∈ F → Return U.v u (s/4) (R*U.S.W s) (H*U.b s) i X := by
  have hμ : IsProbabilityMeasure (P.map f) :=
    (Measure.isProbabilityMeasure_map_iff hS.meas.aemeasurable).mpr inferInstance
  let A := |Real.log p|+1
  have hA : 0 < A := by unfold A; positivity
  have ha : Real.exp (-A) ≤ p := by
    rw [← Real.le_log_iff_exp_le hp]
    unfold A
    linarith only [neg_le_abs (Real.log p)]
  let k := ⌈4*H^2⌉₊
  have hk' : 4*H^2 ≤ k := Nat.le_ceil _
  have hk : 1 ≤ k := by
    have : (1:ℝ) ≤ k := by nlinarith only [hk',hH]
    exact_mod_cast this
  have hk₀ : (0:ℝ) < k := by exact_mod_cast hk
  have hk₂ : (k:ℝ) ≤ 5*H^2 := by
    have := (Nat.ceil_lt_add_one (by positivity : 0 ≤ 4*H^2)).le
    nlinarith only [this,hH]
  let t := s/(4*k)
  have hs' : max t₁ κ.t₀ ≤ U.α*t := by
    unfold t
    rw [← mul_div_assoc]
    exact (le_div_iff₀ (by positivity)).2 hs
  have ht₀ : 0 < t := U.pos_of_ge ((le_max_right _ _).trans hs')
  have hkt : (k:ℝ)*t = s/4 := by unfold t; field_simp
  have hts : t ≤ s := by
    have hk₁ : (1:ℝ) ≤ k := by exact_mod_cast hk
    nlinarith only [hkt,hk₁,ht₀]
  have hW : U.S.W t ≤ U.S.W s := U.W_mono hts
  choose F hF using fun j : Fin k => hS.gain t ((le_max_left _ _).trans hs') (u+(j:ℕ)*t) i
  refine ⟨⋂ j, F j,MeasurableSet.iInter fun j => (hF j).1.1,?_,?_⟩
  · have hh : p^k ≤ (P.map f).real (⋂ j, F j) :=
      Common.panel_product (u := u) hS.clocks ht₀ hp (fun j => (hF j).1.1)
        (fun j => (hF j).2.1) (fun j => (hF j).2.2)
    refine le_trans ?_ ((pow_le_pow_left₀ (Real.exp_pos _).le ha k).trans hh)
    rw [← Real.exp_natCast_mul]
    apply Real.exp_le_exp.2
    change -(5*A)*H^2 ≤ _
    nlinarith only [mul_le_mul_of_nonneg_right hk₂ hA.le]
  · intro X hx hX
    obtain ⟨q,hq,h₁,h₂,h₃,h₄⟩ := turns_join (cut X hx) hk fun j hj =>
      ((hF ⟨j,hj⟩).1.2 X hx).mp (mem_iInter.mp hX _)
    refine ⟨q,hkt ▸ hq,h₁,h₂,fun c hc => (h₃ c hc).trans
      (mul_le_mul_of_nonneg_left hW hR.le),h₄.trans (neg_le_neg ?_)⟩
    exact piece_gain U (zero_le_one.trans hH) hk hk' ((le_max_right _ _).trans hs')

/-- The box i has the panel [b i,b i+s], the centre z i, the site c i of the return and the level
e i. All boxes are changed with the same seeds, each one alone. The failure set T comes before the
law θ, so that one set serves all coupled systems. Off T each single change applies, gives its
return, and has the cost estimate of its panel with the parameter V (e i). -/
theorem single_at {U : Units κ} {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {f : Ω → AxisZ} {C p R t₁ : ℝ} {ν : ℕ}
    (hS : System U P f C ν p R t₁) (cut : ∀ X, RegularAxis X → Cutting X) (hC₁ : 1 ≤ C)
    (hp₀ : 0 < p) (hR : 0 < R) {H : Bool → ℝ} (hH : ∀ l, 1 ≤ H l) {s : ℝ}
    (hs : κ.t₀ ≤ U.α*s)
    (hs' : ∀ l, max t₁ κ.t₀*(4*(⌈4*H l^2⌉₊:ℝ)) ≤ U.α*s) :
    ∀ (I : Type) [Fintype I] (b z : I → ℝ) (c : I → ℤ) (e : I → Bool) (lo hi : ℝ),
      (∀ i, lo ≤ b i ∧ b i+s ≤ hi) →
      ∃ (read : Reader) (k : Request → Rule) (r : I → Request) (o : I → Origin),
        Extraction read ∧ FiniteChanges.{u} P f (P.map f) read k r ∧
        (∀ i, 0 < (r i).band.span ∧ ∀ t y, Insertion.Inside (r i).band (o i) t y →
          t ∈ Ioo (b i+3*s/8) (b i+3*s/8+s/4) ∧ y ∈ siteWindow (c i) (R*U.S.W s)) ∧
        (∀ i, (mass (P.map f) read (r i))⁻¹ ≤ ENNReal.ofReal (Real.exp (rate p*H (e i)^2))) ∧
        ∀ (η : ℝ) (V : Bool → ℝ), 0 < η → (∀ l, 1 ≤ V l) →
          (∀ l, Real.log (Fintype.card I*C/η)+rate p*H l^2 ≤ V l) →
          ∃ T : Set (Clock × Seeds I), MeasurableSet T ∧
            (∀ X Y : Clock, Agree (Region.mk lo hi univ) X.1 Y.1 → ∀ x,
              ((X,x) ∈ T ↔ (Y,x) ∈ T)) ∧
            (∀ θ : Measure Clock, θ.map Subtype.val = P.map f →
              (θ.prod (uniforms I)).real T ≤ η) ∧
            ∀ X x, (X,x) ∉ T → ∀ i, let Z := act read k r o X (x,{i})
              Applies read k r o {i} X.1 x ∧
              Return U.v (b i+3*s/8) (s/4) (R*U.S.W s) (H (e i)*U.b s) (c i) Z.1 ∧
              U.Comparison (1/8) C ν (b i) s (z i) (V (e i)) Z.1 := by
  have hμ : IsProbabilityMeasure (P.map f) :=
    (Measure.isProbabilityMeasure_map_iff hS.meas.aemeasurable).mpr inferInstance
  have hf := hS.meas
  have hq := hS.quiet
  have hp : MeasurePreserving f P (P.map f) := ⟨hf,rfl⟩
  obtain ⟨read,k,he,hM,hC⟩ := hS.rules
  have hs₀ : 0 < s := U.pos_of_ge hs
  have hlev (e : Bool) := level_at hS cut hp₀ hR (hH e) (hs' e)
  intro I _ b z c e lo hi hb
  let u (i : I) : ℝ := b i+3*s/8
  choose F hF hFl hFk hFr using fun i =>
    return_event cut U.v (u i) (s/4) (R*U.S.W s) (H (e i)*U.b s) (c i)
  let r (i : I) : Request := ask (u i) (s/4) (c i) (R*U.S.W s) (F i)
  let o (i : I) : Origin := (u i,0)
  have hs₄ : 0 < s/4 := by positivity
  have hquiet (i : I) : ∀ᵐ ω ∂P, RegularAxis (f ω) ∧ QuietEnds (u i) (s/4) (f ω) := by
    filter_upwards [hq (u i),hq (u i+s/4)] with ω k₁ k₂
    exact ⟨k₁.1,fun z => ⟨k₁.2 z,k₂.2 z⟩⟩
  have hmass (i : I) : ENNReal.ofReal (Real.exp (-rate p*H (e i)^2)) ≤ P.map f (F i) := by
    obtain ⟨F',hF',hpr,hret⟩ := hlev (e i) (u i) (c i)
    refine (ENNReal.ofReal_le_of_le_toReal hpr).trans ?_
    rw [Measure.map_apply hf hF',Measure.map_apply hf (hF i)]
    refine measure_mono_ae ?_
    filter_upwards [hq 0] with ω hω h
    exact (hFr i _ hω.1).mpr (hret _ hω.1 h)
  have hpos (i : I) : 0 < P.map f (F i) :=
    (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).trans_le (hmass i)
  have hask (i : I) : mass (P.map f) read (r i) = P.map f (F i) :=
    ask_mass hf.aemeasurable he hs₄ (hF i) (hFl i) (hquiet i) (hM _ hs₄ _)
  have hadm (i : I) : Admissible (P.map f) read (r i) :=
    (hFk i).admissible hf.aemeasurable he hs₄ (hF i) (hFl i) (hquiet i) (hM _ hs₄ _) (hpos i)
  have hfin := hC I r hadm
  have hin (i : I) (t : ℝ) (y : ℤ) (h : Inside (r i).band (o i) t y) :
      t ∈ Ioo (u i) (u i+s/4) ∧ y ∈ siteWindow (c i) (R*U.S.W s) := by
    refine ⟨h.1,?_⟩
    have h₂ : y-0 ∈ ((Common.strip (s/4) (c i) (R*U.S.W s)).sites : Set ℤ) := h.2
    rwa [Common.strip_sites,sub_zero] at h₂
  have hinv (i : I) : (mass (P.map f) read (r i))⁻¹ ≤
      ENNReal.ofReal (Real.exp (rate p*H (e i)^2)) := by
    rw [hask i,show rate p*H (e i)^2 = -(-rate p*H (e i)^2) by ring,Real.exp_neg,
      ENNReal.ofReal_inv_of_pos (Real.exp_pos _)]
    exact ENNReal.inv_le_inv.mpr (hmass i)
  refine ⟨read,k,r,o,he,hfin,fun i => ⟨hs₄,hin i⟩,hinv,fun η V hη hV hVη => ?_⟩
  choose E hE hEl hEp hEc using fun i => hS.costs s hs (b i) (z i) (V (e i)) (hV _)
  let D (i : I) : Set AxisZ :=
    E i ∩ ({X | Still read (b i) X} ∩ {X | Still read (b i+s) X})
  have hD (i : I) : MeasurableSet (D i) :=
    (hE i).inter ((still_meas he _).inter (still_meas he _))
  have hsub (i : I) (t : ℝ) (y : ℤ) (h : Inside (r i).band (o i) t y) : t ∈ Ioo lo hi := by
    obtain ⟨⟨h₁,h₂⟩,-⟩ := hin i t y h
    obtain ⟨h₃,h₄⟩ := hb i
    change b i+3*s/8 < t at h₁
    change t < b i+3*s/8+s/4 at h₂
    exact ⟨by linarith,by linarith⟩
  have hsucc (i : I) : ∀ X, RegularAxis X →
      (∀ z, ¬ Launch X (o i).1 z ∧ ¬ Launch X ((o i).1+(r i).band.span) z) →
      X ∈ SuccessAt read (r i) (o i) → X ∈ F i := fun X hx hX h =>
    (ask_iff he hs₄ (hFl i) hx hX).mp h
  refine ⟨⋃ i, failed read k r o i (F i ∩ D i),
    MeasurableSet.iUnion fun i => failed_meas hfin.1 i ((hF i).inter (hD i)),?_,?_,?_⟩
  · intro X Y h x
    simp only [mem_iUnion]
    refine exists_congr fun i => failed_agree he (fun _ => hs₄) hsub h x i ?_
    obtain ⟨h₃,h₄⟩ := hb i
    have l₁ := local_mono (R := Region.mk lo hi univ) (hFl i)
      (show lo ≤ b i+3*s/8 by linarith) (show b i+3*s/8+s/4 ≤ hi by linarith) (subset_univ _)
    have l₂ := local_mono (R := Region.mk lo hi univ) (hEl i) h₃ h₄ subset_rfl
    have l₃ := still_local he (lo := lo) (hi := hi) (t := b i) ⟨h₃,by linarith⟩
    have l₄ := still_local he (lo := lo) (hi := hi) (t := b i+s) ⟨by linarith,h₄⟩
    intro X Y hx hy h
    exact congrArg₂ And (l₁ X Y hx hy h) (congrArg₂ And (l₂ X Y hx hy h)
      (congrArg₂ And (l₃ X Y hx hy h) (l₄ X Y hx hy h)))
  · intro θ hθ
    refine ENNReal.toReal_le_of_le_ofReal hη.le ((measure_iUnion_fintype_le _ _).trans ?_)
    have hone (i : I) : (θ.prod (uniforms I)) (failed read k r o i (F i ∩ D i)) ≤
        ENNReal.ofReal (η/Fintype.card I) := by
      refine (failed_prob hfin hp hθ i (hF i) (hD i) (hsucc i)).trans ?_
      have hn : (0:ℝ) < Fintype.card I := Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨i⟩)
      have hP : P {ω | f ω ∉ D i} ≤ ENNReal.ofReal (C*Real.exp (-V (e i))) := by
        refine le_trans (measure_mono_ae ?_) (ENNReal.le_ofReal_iff_toReal_le (by finiteness)
          (by positivity) |>.mpr (hEp i))
        filter_upwards [hq (b i),hq (b i+s)] with ω k₁ k₂ h h'
        exact h ⟨h',(still_iff he k₁.1).mpr k₁.2,(still_iff he k₁.1).mpr k₂.2⟩
      refine (mul_le_mul' (hinv i) hP).trans ?_
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
      refine ENNReal.ofReal_le_ofReal ?_
      have hh := parameter (C := C) (zero_lt_one.trans_le hC₁) hη (Fintype.card I)
        (u := V (e i)-rate p*H (e i)^2) (by linarith [hVη (e i)])
      rw [le_div_iff₀ hn]
      calc _ = Fintype.card I*(C*(Real.exp (rate p*H (e i)^2)*Real.exp (-V (e i)))) := by ring
        _ = Fintype.card I*(C*Real.exp (-(V (e i)-rate p*H (e i)^2))) := by
            rw [← Real.exp_add]; congr 3; ring
        _ ≤ η := hh
    refine (Finset.sum_le_sum fun i _ => hone i).trans ?_
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    rcases (Fintype.card I).eq_zero_or_pos with h | h
    · simp [h]
    · have hn : (0:ℝ) < Fintype.card I := Nat.cast_pos.mpr h
      rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul hn.le,mul_div_cancel₀ _ hn.ne']
  · intro X x h i
    simp only [mem_iUnion,not_exists] at h
    have ha : Applies read k r o {i} X.1 x := by
      by_contra hn
      exact h i (.inl hn)
    have hd : (act read k r o X (x,{i})).1 ∈ F i ∩ D i := by
      by_contra hn
      exact h i (.inr hn)
    have hx := (act read k r o X (x,{i})).2
    obtain ⟨hd₁,hd₂,hd₃,hd₄⟩ := hd
    exact ⟨ha,(hFr i _ hx).mp hd₁,hEc i _ hx
      (fun z => ⟨(still_iff he hx).mp hd₃ z,(still_iff he hx).mp hd₄ z⟩) hd₂⟩

end TetrominoDeposition.Mix.Strip
