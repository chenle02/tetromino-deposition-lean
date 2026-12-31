/-
Le Chen. L:mix-n-g02 for the model: E:mix-n-g02-4. All E
streams and the S streams up to the cut decide whether two best paths can meet and fix the gap
up to the S counts of the two starts, which are independent of them. Book, Chapter 19.
-/
module

public import TetrominoDeposition.Mix.PriceMass
public import TetrominoDeposition.Mix.PriceSilence
public import TetrominoDeposition.Ages.PinnedInputRead
public import TetrominoDeposition.Ages.ScoreSupplyLine
public import TetrominoDeposition.Speed.AffineTails.LTClock
public import TetrominoDeposition.Cell.DisjointRegions
public import TetrominoDeposition.Cell.StreamSteps

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Function Filter
open scoped NNReal ENNReal

namespace TetrominoDeposition.Mix

open Graphical (Counts Time ring)
open Ages (Diagram)
open Cell

universe v

/-- All of every E stream, and every S stream up to the time c. -/
def keptTimes (c : Time) (p : Tag) : Set Time := if p.2 then univ else Iic c

/-- The S stream of one site between c and e. -/
def startTimes (c e : Time) (y : ℤ) (p : Tag) : Set Time := if p = (y,false) then Ioc c e else ∅

def keptCut (c : Time) (p : Tag) (t : Time) : Time := if p.2 then t else min t c

lemma region_read {A : Tag → Set Time} {x : ClockField} {p : Tag} {s t : Time}
    (h : s ≤ t ∧ Ioc s t ⊆ A p) : region A x (p,s,t) = x p t - x p s := by
  simp only [region]
  rw [ite_eq_left h]

/-- The counts of the kept part. -/
def keptRead (c : Time) (o : Observation → ℕ) : ClockField := fun p t => o (p,0,keptCut c p t)

lemma keptRead_meas (c : Time) : Measurable (keptRead c) :=
  Measurable.of_eval fun _ => Measurable.of_eval fun _ => measurable_pi_apply _

variable {S : Type v} [MeasurableSpace S] (X : Diagram S)

def kept (c : Time) (ω : S) : ClockField :=
  keptRead c (region (keptTimes c) (clocksOf X.N X.B ω))

lemma kept_meas (c : Time) : Measurable (kept X c) :=
  (keptRead_meas c).comp ((region_meas _).comp (clocks_meas X.clocks))

lemma kept_eq (c : Time) : ∀ᵐ ω ∂X.law, ∀ p t,
    kept X c ω p t = clocksOf X.N X.B ω p (keptCut c p t) := by
  filter_upwards [field_paths X.clocks] with ω hω p t
  have h : (0 : Time) ≤ keptCut c p t ∧ Ioc 0 (keptCut c p t) ⊆ keptTimes c p := by
    refine ⟨zero_le,fun u hu => ?_⟩
    unfold keptTimes
    split_ifs with hp
    · trivial
    · have h2 := hu.2
      rw [keptCut, ite_eq_right hp] at h2
      exact h2.trans (min_le_right _ _)
  exact (region_read h).trans (by rw [(hω p).1, tsub_zero])

/-- The S count of the site y between c and e. -/
def startCount (c e : Time) (y : ℤ) (ω : S) : ℕ :=
  stream false (X.N ω) (X.B ω) y e - stream false (X.N ω) (X.B ω) y c

lemma startCount_read {c e : Time} (h : c ≤ e) (y : ℤ) : startCount X c e y =
    fun ω => region (startTimes c e y) (clocksOf X.N X.B ω) ((y,false),c,e) := by
  funext ω
  have h' : c ≤ e ∧ Ioc c e ⊆ startTimes c e y (y,false) := ⟨h,by simp [startTimes]⟩
  exact (region_read (x := clocksOf X.N X.B ω) h').symm

lemma startCount_meas (c e : Time) (h : c ≤ e) (y : ℤ) : Measurable (startCount X c e y) := by
  rw [startCount_read X h]
  exact (measurable_pi_apply ((y,false),c,e)).comp
    ((region_meas (startTimes c e y)).comp (clocks_meas X.clocks))

/-- The kept field and the two S counts of the starts. -/
theorem start_indep {c e : Time} (h : c ≤ e) {m : ℤ} (hm : m ≠ 0) :
    IndepFun (startCount X c e 0) (startCount X c e m) X.law ∧
      IndepFun (kept X c) (fun ω => (startCount X c e 0 ω,startCount X c e m ω)) X.law := by
  let A : Fin 3 → Tag → Set Time := ![keptTimes c,startTimes c e 0,startTimes c e m]
  have d0 (y : ℤ) (p : Tag) : Disjoint (keptTimes c p) (startTimes c e y p) := by
    unfold keptTimes startTimes
    by_cases hp : p = (y,false)
    · subst hp
      simp only [Bool.false_eq_true, ite_true, ite_false]
      exact disjoint_left.mpr fun u hu hv => hv.1.not_ge hu
    · rw [ite_eq_right hp]; exact disjoint_empty _
  have d1 (p : Tag) : Disjoint (startTimes c e 0 p) (startTimes c e m p) := by
    unfold startTimes
    by_cases hp : p = (0,false)
    · rw [ite_eq_right (c := p = (m,false)) (by rw [hp]; simpa using hm.symm)]
      exact disjoint_empty _
    · rw [ite_eq_right hp]; exact empty_disjoint _
  have hd : ∀ p, Pairwise fun i j => Disjoint (A i p) (A j p) := by
    intro p i j hij
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact d0 0 p
    · exact d0 m p
    · exact (d0 0 p).symm
    · exact absurd rfl hij
    · exact d1 p
    · exact (d0 m p).symm
    · exact (d1 p).symm
    · exact absurd rfl hij
  have hi := regions_independent X.clocks hd
  have hA (i) : Measurable (region (A i) ∘ clocksOf X.N X.B) :=
    (region_meas (A i)).comp (clocks_meas X.clocks)
  rw [startCount_read X h, startCount_read X h]
  constructor
  · exact (hi.indepFun (i := 1) (j := 2) (by decide)).comp
      (measurable_pi_apply ((0,false),c,e)) (measurable_pi_apply ((m,false),c,e))
  · have h2 := (hi.indepFun_prodMk hA 1 2 0 (by decide) (by decide)).symm
    exact h2.comp (keptRead_meas c)
      (((measurable_pi_apply ((0,false),c,e)).comp measurable_fst).prodMk
        ((measurable_pi_apply ((m,false),c,e)).comp measurable_snd))

section Read

variable {X}

/-- The kept field shows every slab that ends by the cut. -/
lemma kept_sees {a p s : ℝ} (ha : 0 ≤ a) (hp : 0 ≤ p) (hs : a + p ≤ s) :
    X.Sees (kept X (X.physical s)) a p := by
  have hf := ((Ages.lineSupply.{v}).2.2.2.2.2 X.α S X.law X.N X.B X.clocks).2.2
  refine ⟨_,(hf (fun _ => X.physical p)).1.comp (hf (fun _ => X.physical a)).2.1,?_⟩
  filter_upwards [kept_eq X (X.physical s)] with ω hω
  have cut (q : Tag) {t : Time} (ht : t ≤ X.physical s) : keptCut (X.physical s) q t = t := by
    unfold keptCut
    split_ifs
    · rfl
    · exact min_eq_left ht
  funext q t
  have h1 : X.physical a + min t (X.physical p) ≤ X.physical s :=
    (add_le_add le_rfl (min_le_right _ _)).trans
      ((X.physical_add ha hp).symm.le.trans (X.physical_mono hs))
  have h2 := X.physical_mono ((le_add_of_nonneg_right hp).trans hs)
  simp only [Diagram.piece,through,restart,comp_apply,hω,cut q h1,cut q h2]
  rfl

lemma reads_equal {Y : S → ClockField} {F G : S → ℝ}
    (hF : ∃ f : ClockField → ℝ, Measurable f ∧ F =ᵐ[X.law] f ∘ Y)
    (hG : ∃ g : ClockField → ℝ, Measurable g ∧ G =ᵐ[X.law] g ∘ Y) (c : ℝ) :
    X.Reads Y {ω | F ω = G ω + c} := by
  obtain ⟨f,mf,ef⟩ := hF
  obtain ⟨g,mg,eg⟩ := hG
  refine ⟨{y | f y = g y + c},measurableSet_eq_fun mf (mg.add_const c),?_⟩
  filter_upwards [ef,eg] with ω h1 h2
  change (F ω = G ω + c) ↔ (f (Y ω) = g (Y ω) + c)
  rw [h1, h2]
  rfl

lemma kernel : X.KernelInput := Speed.AffineTails.kernelInput_of_model X
  Ages.lineSupply.{v}

/-- Whether two best paths can meet is decided by the kept field. -/
lemma kept_meets {a p : ℝ} (ha : 0 ≤ a) (hp : 0 ≤ p) (m : ℕ) :
    X.Reads (kept X (X.physical (a+p))) (meetsAt X a p m) := by
  have w := kept_sees (X := X) ha hp le_rfl
  have g0 (y : ℤ) := (kept_sees (X := X) le_rfl (add_nonneg ha hp) (zero_add _).le).score_reader
    kernel le_rfl (add_nonneg ha hp) 0 y
  have g1 (y : ℤ) := (kept_sees (X := X) (s := a+p) le_rfl ha (by linarith)).score_reader
    kernel le_rfl ha 0 y
  let q := fun (k i y : ℤ) => X.d * k - X.drift * p + 0 * ((i : ℝ) - y)
  have h := Diagram.reads_exists (X := X) (Y := kept X (X.physical (a+p)))
    (P := fun (j : ℤ × ℤ × ℤ) ω => (X.slabWeight a p j.1 0 ω = ↑j.2.1 ∧
      X.slabWeight a p j.1 m ω = ↑j.2.2) ∧
      X.score 0 (a+p) 0 0 ω = X.score 0 a 0 j.1 ω + q j.2.1 j.1 0 ∧
      X.score 0 (a+p) 0 m ω = X.score 0 a 0 j.1 ω + q j.2.2 j.1 m) fun j =>
    ((w.weight kernel ha hp j.1 0 j.2.1).inter (w.weight kernel ha hp j.1 m j.2.2)).inter
      ((reads_equal (g0 0) (g1 j.1) _).inter (reads_equal (g0 m) (g1 j.1) _))
  refine h.congr (ae_of_all _ fun ω => ?_)
  constructor
  · rintro ⟨i,_,_,⟨k,h1,rfl⟩,⟨l,h2,rfl⟩,h3,h4⟩
    exact ⟨(i,k,l),⟨h1,h2⟩,h3,h4⟩
  · rintro ⟨⟨i,k,l⟩,⟨h1,h2⟩,h3,h4⟩
    exact ⟨i,_,_,⟨k,h1,rfl⟩,⟨l,h2,rfl⟩,h3,h4⟩

/-- At the cut the gap is √α times an integer read from the kept field. -/
lemma kept_gap {s : ℝ} (hs : 0 ≤ s) (m : ℕ) : ∃ R : ClockField → ℤ, Measurable R ∧
    ∀ᵐ ω ∂X.law, priceGap X s m ω = X.d * R (kept X (X.physical s) ω) := by
  have g (y : ℤ) := (kept_sees (X := X) (s := s) le_rfl hs (zero_add _).le).score_reader
    kernel le_rfl hs 0 y
  obtain ⟨R,hR,h⟩ := Diagram.reads_choose (fun k : ℤ => reads_equal (g 0) (g m) (X.d * k))
  refine ⟨R,hR,?_⟩
  filter_upwards [h,X.kernel_search] with ω h hω
  obtain ⟨i,k,-,e1⟩ := Diagram.score_winner hω.1 hω.2 0 s 0 (0:ℤ)
  obtain ⟨j,l,-,e2⟩ := Diagram.score_winner hω.1 hω.2 0 s 0 (m:ℤ)
  have := h ⟨k-l,by
    refine (e1.trans ?_).trans (congrArg (· + X.d * ((k-l : ℤ) : ℝ)) e2.symm)
    push_cast; ring⟩
  change X.score 0 s 0 0 ω = X.score 0 s 0 m ω + _ at this
  rw [priceGap, this, add_sub_cancel_left]

/-- Silence of an E stream is decided by the kept field. -/
lemma kept_silent (c s v : Time) (y : ℤ) : X.Reads (kept X c) (silent X s v y) := by
  refine ⟨{x | x (y,true) (X.physical s) = x (y,true) (X.physical (s+v))},
    measurableSet_eq_fun ((measurable_pi_apply _).comp (measurable_pi_apply _))
      ((measurable_pi_apply _).comp (measurable_pi_apply _)),?_⟩
  filter_upwards [kept_eq X c] with ω hω
  change (_ = _) ↔ (kept X c ω _ _ = kept X c ω _ _)
  rw [hω, hω]
  exact Iff.rfl

end Read

lemma start_count (s v : Time) (y : ℤ) : ∀ᵐ ω ∂X.law, silenceStep X s v y ω =
    X.d * startCount X (X.physical s) (X.physical (s+v)) y ω - X.drift * v := by
  filter_upwards [field_paths X.clocks] with ω hω
  have hm : stream false (X.N ω) (X.B ω) y (X.physical s) ≤
      stream false (X.N ω) (X.B ω) y (X.physical (s+v)) :=
    (hω (y,false)).2 (X.physical_mono (by exact_mod_cast (le_self_add : s ≤ s+v)))
  rw [silenceStep, sNoise, sNoise, startCount, Nat.cast_sub hm, NNReal.coe_add]
  ring

/-- E:mix-n-g02-4 on silence at both starts in the last v units, v ≤ 1/16. -/
theorem start_mass (a p v : Time) (hv : 0 < v) (hv1 : (v : ℝ) ≤ 1/16) (m : ℕ) (hm : 1 ≤ m)
    (A : Set ℤ) :
    X.law (silent X (a+p) v 0 ∩ silent X (a+p) v m ∩ meetsAt X a (p+v) m ∩
        gapIn X (a+p+v) m A) ≤
      ENNReal.ofReal (8 * v) + 2 * ENNReal.ofReal (2 * Real.exp 1 / √(v : ℝ) * X.d) *
        ∑' z : A, X.law (meetsAt X a (p+v) m ∩
          {ω | |priceGap X (a+p+v) m ω - X.d * (z : ℤ)| ≤ 1}) := by
  set c := X.physical (a+p) with hc
  set e := X.physical (a+p+v) with he
  have hce : c ≤ e := X.physical_mono (by linarith [v.coe_nonneg])
  obtain ⟨R,hR,gR⟩ := kept_gap (X := X) (add_nonneg a.coe_nonneg p.coe_nonneg) m
  obtain ⟨U,hU,eU⟩ := ((kept_silent (X := X) c (a+p) v 0).inter (kept_silent c (a+p) v m)).inter
    (kept_meets (X := X) a.coe_nonneg p.coe_nonneg m)
  obtain ⟨i1,i2⟩ := start_indep X hce (m := m) (by omega)
  have law (y : ℤ) := stream_law X.clocks y false hce
  have hd : 0 < X.d := Real.sqrt_pos.mpr X.pos
  have hrate : ((intensity X.α false * (e - c) : ℝ≥0) : ℝ) =
      v * ((1 - (X.α : ℝ)) / X.α) := by
    have h1 : e = c + X.physical v := by
      rw [he, hc, X.physical_add (add_nonneg a.coe_nonneg p.coe_nonneg) v.coe_nonneg]
    have h2 : ((X.physical v : Time) : ℝ) = v / X.α :=
      Real.coe_toNNReal _ (div_nonneg v.coe_nonneg X.pos.le)
    have h3 : ((intensity X.α false : Time) : ℝ) = 1 - X.α :=
      NNReal.coe_sub (show fraction X.α ≤ 1 from X.α.property.2)
    rw [h1, add_tsub_cancel_left, NNReal.coe_mul, h2, h3]
    ring
  have key := count_mass (P := X.law) (kept_meas X c) (startCount_meas X c e hce 0)
    (startCount_meas X c e hce m) i1 i2 (law 0) (law m) X.pos (v := v) hv hv1 hrate hU hR A
  have ev : ∀ᵐ ω ∂X.law, (ω ∈ silent X (a+p) v 0 ∩ silent X (a+p) v m ∩ meetsAt X a (p+v) m ↔
      kept X c ω ∈ U) ∧ (kept X c ω ∈ U → priceGap X (a+p+v) m ω =
        X.d *
          ((R (kept X c ω) + ((startCount X c e 0 ω : ℤ) - startCount X c e m ω) : ℤ) : ℝ)) := by
    filter_upwards [eU,gR,silent_meets X,start_count X (a+p) v 0,start_count X (a+p) v m]
      with ω h1 h2 h3 h4 h5
    refine ⟨⟨fun h => h1.mp ⟨h.1,((h3 a p v m h.1.1 h.1.2).1).mp h.2⟩,fun h => ?_⟩,fun h => ?_⟩
    · have k := h1.mpr h
      exact ⟨k.1,((h3 a p v m k.1.1 k.1.2).1).mpr k.2⟩
    · have k := h1.mpr h
      rw [(h3 a p v m k.1.1 k.1.2).2, h2, h4, h5]
      push_cast
      ring
  refine le_trans (measure_mono_ae ?_) (key.trans ?_)
  · filter_upwards [ev] with ω h k
    have hk := h.1.mp k.1
    obtain ⟨z,hz,hz'⟩ := k.2
    refine ⟨hk,?_⟩
    rw [h.2 hk] at hz'
    have := mul_left_cancel₀ hd.ne' hz'
    exact (Int.cast_injective this) ▸ hz
  · refine add_le_add le_rfl (mul_le_mul_right ?_ _)
    refine tsum_le_tsum fun z => measure_mono_ae ?_
    filter_upwards [ev] with ω h k
    refine ⟨(h.1.mpr k.1).2,?_⟩
    change |_| ≤ 1
    rw [h.2 k.1, ← mul_sub]
    exact k.2

/-- An E launch at a given site within v units has probability at most v. -/
lemma start_loud (s v : Time) (y : ℤ) : X.law (silent X s v y)ᶜ ≤ ENNReal.ofReal v := by
  have hce : X.physical s ≤ X.physical (s+v) :=
    X.physical_mono (by linarith [v.coe_nonneg])
  have l := stream_law X.clocks y true hce
  have hrate : ((intensity X.α true * (X.physical (s+v) - X.physical s) : ℝ≥0) : ℝ) = v := by
    have h2 : ((X.physical v : Time) : ℝ) = v / X.α :=
      Real.coe_toNNReal _ (div_nonneg v.coe_nonneg X.pos.le)
    have h3 : ((intensity X.α true : Time) : ℝ) = X.α := rfl
    rw [X.physical_add s.coe_nonneg v.coe_nonneg, add_tsub_cancel_left, NNReal.coe_mul, h2, h3,
      mul_div_cancel₀ _ X.pos.ne']
  have hz := l.measureReal_eq (p := fun k => k = 0) (measurableSet_singleton (0:ℕ))
  let Z : Set S := {ω | stream true (X.N ω) (X.B ω) y (X.physical (s+v)) -
    stream true (X.N ω) (X.B ω) y (X.physical s) = 0}
  have hz' : X.law.real Z = Real.exp (-v) := by
    refine hz.trans ?_
    change (poissonMeasure _).real {0} = _
    rw [poissonMeasure_real_singleton, hrate]
    simp
  have hZ : Z ≤ᵐ[X.law] silent X s v y := by
    filter_upwards [field_paths X.clocks] with ω hω h
    exact ((hω (y,true)).2 hce).antisymm (tsub_eq_zero_iff_le.mp h)
  have hn : NullMeasurableSet (silent X s v y) X.law :=
    (kept_silent (X := X) 0 s v y).nullSet (kept_meas X 0)
  rw [← ofReal_measureReal, measureReal_compl₀ hn, probReal_univ]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 : Real.exp (-v) ≤ X.law.real (silent X s v y) :=
    hz' ▸ ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hZ)
  linarith [Real.add_one_le_exp (-(v : ℝ))]

/-- For a short age two best paths rarely meet by half of it. -/
theorem meet_short {T : ℝ} (hT : 0 ≤ T) {m : ℕ} (hm : 1 ≤ m) :
    X.law (canMeet X T m) ≤ ENNReal.ofReal T := by
  let h : Time := ⟨T/2,by linarith⟩
  have h1 : canMeet X T m ≤ᵐ[X.law] (silent X h h 0)ᶜ ∪ (silent X h h m)ᶜ := by
    filter_upwards [silent_apart X] with ω hω hc
    by_contra hno
    rw [mem_union, not_or, notMem_compl_iff, notMem_compl_iff] at hno
    rw [canMeet_eq] at hc
    exact hω h h m hm hno.1 hno.2 hc
  refine (measure_mono_ae h1).trans ((measure_union_le _ _).trans ((add_le_add
    (start_loud X h h 0) (start_loud X h h m)).trans_eq ?_))
  rw [← ENNReal.ofReal_add h.coe_nonneg h.coe_nonneg]
  exact congrArg _ (add_halves T)

/-- Step 1 of L:mix-n-g02. The book has the error 10τ and the constant 2L√α, L = 2e/√τ. -/
theorem price_set_mass {T : ℝ} {v : Time} (hv : 0 < v) (hv1 : (v : ℝ) ≤ 1/16) (hT : v ≤ T/2)
    {m : ℕ} (hm : 1 ≤ m) (A : Set ℤ) :
    X.law (canMeet X T m ∩ gapIn X T m A) ≤ ENNReal.ofReal (10 * v) +
      2 * ENNReal.ofReal (2 * Real.exp 1 / √(v : ℝ) * X.d) *
        ∑' z : A, X.law (canMeet X T m ∩ {ω | |priceGap X T m ω - X.d * (z : ℤ)| ≤ 1}) := by
  let a : Time := ⟨T/2,v.coe_nonneg.trans hT⟩
  let p : Time := ⟨T/2 - v,sub_nonneg.mpr hT⟩
  have e1 : (p : ℝ) + v = T/2 := sub_add_cancel _ _
  have e2 : (a : ℝ) + p + v = T := by rw [add_assoc, e1]; exact add_halves T
  have h := start_mass X a p v hv hv1 m hm A
  rw [e1, e2] at h
  simp only [canMeet_eq]
  refine (measure_mono fun ω hω => ?_ : _ ≤ X.law ((silent X (a+p) v 0)ᶜ ∪
    (silent X (a+p) v m)ᶜ ∪ (silent X (a+p) v 0 ∩ silent X (a+p) v m ∩ meetsAt X (T/2) (T/2) m ∩
      gapIn X T m A))).trans ?_
  · by_cases h0 : ω ∈ silent X (a+p) v 0
    · by_cases h1 : ω ∈ silent X (a+p) v m
      · exact .inr ⟨⟨⟨h0,h1⟩,hω.1⟩,hω.2⟩
      · exact .inl (.inr h1)
    · exact .inl (.inl h0)
  · refine (measure_union_le _ _).trans ((add_le_add ((measure_union_le _ _).trans (add_le_add
      (start_loud X _ _ _) (start_loud X _ _ _))) h).trans_eq ?_)
    rw [← add_assoc, ← ENNReal.ofReal_add v.coe_nonneg v.coe_nonneg,
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 3
    ring

end TetrominoDeposition.Mix
