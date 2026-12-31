/-
Le Chen. The law of the hybrid pair. Left of the site u the input is the input of the first
kernel; right of u + 2 w it is the reverse input of the second kernel from the output of the
first. Off the hole [z - 3 w, z + 5 w] this pair has the law, up to a small error, of the
input with the output of the first kernel on the left and of an independent second kernel on
the right. Book, Chapter 18 (there with conditional laws).
-/
module

public import TetrominoDeposition.Goe.Jump.Localize

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Function
open scoped ENNReal

namespace TetrominoDeposition.Goe.Jump

set_option linter.unusedSectionVars false

/-- The profile minus its value at c. -/
def pin (c : ℚ) (G : Path) : Path := fun q => G q - G c

@[fun_prop] lemma pin_comp {α : Type*} [MeasurableSpace α] {f : α → Path} (hf : Measurable f)
    (c : ℚ) : Measurable fun a => pin c (f a) :=
  measurable_pi_iff.2 fun q => ((measurable_pi_apply q).comp hf).sub
    ((measurable_pi_apply c).comp hf)

@[fun_prop] lemma clip_comp {α : Type*} [MeasurableSpace α] {f : α → Path} (hf : Measurable f)
    (J : Set ℚ) : Measurable fun a => clip J (f a) := (clip_meas J).comp hf

attribute [fun_prop] act_comp

lemma pin_meas (c : ℚ) : Measurable (pin c) :=
  measurable_pi_iff.2 fun q => (measurable_pi_apply q).sub (measurable_pi_apply c)

/-- The reverse action, for the transposed kernel k. -/
def backW (W : Set ℚ) (c : ℚ) (k : Ker) (Y : Path) : Path := fun q => -act W c k (fun r => -Y r) q

def back (k : Ker) (Y : Path) : Path := backW univ 0 k Y

lemma neg_meas : Measurable fun (G : Path) q => -G q :=
  measurable_pi_iff.2 fun q => (measurable_pi_apply q).neg

lemma backW_shift (W : Set ℚ) (c : ℚ) (k : Ker) (Y : Path) (r : ℝ) :
    backW W c k (fun q => Y q - r) = fun q => backW W c k Y q - r := by
  ext q
  have := congrFun (act_shift W c k (fun q => -Y q) r) q
  simp only [backW]
  rw [show (fun q => -(Y q - r)) = fun q => -Y q + r by ext q; ring, this]
  ring

lemma act_pin (W : Set ℚ) (b : ℚ) (k : Ker) (G : Path) (c : ℚ) :
    act W b k (pin c G) = fun y => act W b k G y - G c := by
  have := act_shift W b k G (-G c)
  simp only [← sub_eq_add_neg] at this
  exact this

@[fun_prop] lemma backW_comp {α : Type*} [MeasurableSpace α] {f : α → Ker} {g : α → Path}
    (hf : Measurable f) (hg : Measurable g) (W : Set ℚ) (b : ℚ) :
    Measurable fun a => backW W b (f a) (g a) :=
  neg_meas.comp (act_comp hf (neg_meas.comp hg) W b)

lemma backW_congr {W : Set ℚ} {b : ℚ} (hb : b ∈ W) (k : Ker) {G G' : Path}
    (h : ∀ q ∈ W, G q = G' q) : backW W b k G = backW W b k G' := by
  ext q
  simp only [backW]
  rw [act_congr hb k (G' := fun r => -G' r) fun q hq => by rw [h q hq]]

/-- The laws of the two kernels, of the transposed second kernel and of the path. -/
structure Kit (κ₁ κ₂ κ' : Measure Ker) (β : Measure Path) (w ρ l m₀ ε : ℝ) : Prop where
  first : Spread κ₁ β 3 ρ l ε
  reverse : Spread κ' β 2 ρ l ε
  sign : β.map (fun (G : Path) q => -G q) = β
  still₁ : (κ₁.prod β).map (fun z => pin 0 (act univ 0 z.1 z.2)) = β
  still₂ : (κ₂.prod β).map (fun z => pin 0 (act univ 0 z.1 z.2)) = β
  pair : (κ₂.prod β).map (fun z => (z.2, act univ 0 z.1 z.2)) =
    (κ'.prod β).map fun z => (pin 0 (back z.1 z.2), fun q => z.2 q - back z.1 z.2 0)
  level : ∀ (a u e : ℝ) (c : ℚ), -m₀ ≤ a → a ≤ c → c ≤ u → u + w ≤ e → e ≤ m₀ →
    TV ε ((κ₁.prod β).map fun z => (clip (rats (Icc a u)) (pin c z.2),
        clip (rats (Icc (u + w) e)) (act univ 0 z.1 (pin c z.2))))
      ((κ₂.prod β).map fun z => (clip (rats (Icc a u)) (pin c z.2),
        clip (rats (Icc (u + w) e)) (act univ 0 z.1 (pin c z.2))))

section Perm

variable {A₁ A₂ A₃ X Y : Type*} [MeasurableSpace A₁] [MeasurableSpace A₂] [MeasurableSpace A₃]
  [MeasurableSpace X] [MeasurableSpace Y] (μ : Measure A₁) (ν : Measure A₂) (ρ : Measure A₃)
  [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ]

lemma perm_assoc {g : A₁ × A₂ × A₃ → Y} (mg : Measurable g) :
    ((μ.prod ν).prod ρ).map (fun z => g (z.1.1, z.1.2, z.2)) = (μ.prod (ν.prod ρ)).map g := by
  have e := (measurePreserving_prodAssoc μ ν ρ).map_eq
  rw [← e, Measure.map_map mg MeasurableEquiv.prodAssoc.measurable]
  rfl

lemma perm_left {g : A₂ × A₁ × A₃ → Y} (mg : Measurable g) :
    (μ.prod (ν.prod ρ)).map (fun z => g (z.2.1, z.1, z.2.2)) = (ν.prod (μ.prod ρ)).map g := by
  have m1 : Measurable fun z : A₁ × A₂ × A₃ => g (z.2.1, z.1, z.2.2) :=
    mg.comp ((measurable_fst.comp measurable_snd).prodMk
      (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))
  rw [← perm_assoc μ ν ρ m1, ← perm_assoc ν μ ρ mg, ← Measure.prod_swap (μ := ν) (ν := μ)]
  have e := Measure.map_prod_map (ν.prod μ) ρ (measurable_swap (α := A₂) (β := A₁)) measurable_id
  rw [Measure.map_id] at e
  have m2 : Measurable fun z : (A₁ × A₂) × A₃ => g (z.1.2, z.1.1, z.2) :=
    mg.comp ((measurable_snd.comp measurable_fst).prodMk
      ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
  rw [e, Measure.map_map m2 (measurable_swap.prodMap measurable_id)]
  rfl

/-- The factor ρ enters through the random element p alone. -/
lemma inner_law {A₄ : Type*} [MeasurableSpace A₄] {ρ' : Measure A₄} [IsProbabilityMeasure ρ']
    {p : A₃ → X} {p' : A₄ → X} (mp : Measurable p) (mp' : Measurable p')
    (h : ρ.map p = ρ'.map p') {g : A₁ × X → Y} (mg : Measurable g) :
    (μ.prod ρ).map (fun z => g (z.1, p z.2)) = (μ.prod ρ').map fun z => g (z.1, p' z.2) := by
  have e := Measure.map_prod_map μ ρ measurable_id mp
  have e' := Measure.map_prod_map μ ρ' measurable_id mp'
  rw [Measure.map_id, h] at e
  rw [Measure.map_id] at e'
  have := e.symm.trans e'
  have t := congrArg (Measure.map g) this
  rw [Measure.map_map mg (measurable_id.prodMap mp),
    Measure.map_map mg (measurable_id.prodMap mp')] at t
  exact t

end Perm

section Chain

variable {κ₁ κ₂ κ' : Measure Ker} {β : Measure Path} [IsProbabilityMeasure κ₁]
  [IsProbabilityMeasure κ₂] [IsProbabilityMeasure κ'] [IsProbabilityMeasure β]
  {w ρ l m₀ ε : ℝ}

/-- The reverse output of an interval from a random profile whose increments have the law of the
path, on the enlarged window. -/
lemma Kit.back_window (kit : Kit κ₁ κ₂ κ' β w ρ l m₀ ε) (hε : 0 ≤ ε) {Ξ : Type*}
    [MeasurableSpace Ξ] {ξ : Measure Ξ} [IsProbabilityMeasure ξ] {Y : Ξ → Path}
    (mY : Measurable Y) (law : ξ.map (fun x => pin 0 (Y x)) = β) {a b : ℝ} {c : ℚ} (hab : a ≤ b)
    (hl : b - a ≤ l) (hc : (c : ℝ) ∈ Icc (a - ρ) (b + ρ)) :
    TV ε ((κ'.prod ξ).map fun z => (z.2, clip (rats (Icc a b)) (back z.1 (Y z.2))))
      ((κ'.prod ξ).map fun z => (z.2, clip (rats (Icc a b))
        (backW (rats (Icc (a - ρ) (b + ρ))) c z.1 (Y z.2)))) := by
  have mp : Measurable fun x => pin 0 (Y x) := (pin_meas 0).comp mY
  have mY' : Measurable fun x => (fun q => -pin 0 (Y x) q : Path) := neg_meas.comp mp
  have law' : ξ.map (fun x => (fun q => -pin 0 (Y x) q : Path)) = β := by
    have := congrArg (Measure.map fun (G : Path) q => -G q) law
    rw [Measure.map_map neg_meas mp, kit.sign] at this
    exact this
  have h := kit.reverse.window one_le_two hε mY' law' hab hl hc
  let J := rats (Icc a b)
  let φ : Ξ × Path → Ξ × Path := fun z => (z.1, clip J fun q => -z.2 q + Y z.1 0)
  have mφ : Measurable φ := measurable_fst.prodMk ((clip_meas J).comp (measurable_pi_iff.2
    fun q => ((measurable_pi_apply q).comp measurable_snd).neg.add
      ((measurable_pi_apply 0).comp (mY.comp measurable_fst))))
  have h' := h.map mφ
  have mo (W : Set ℚ) (c : ℚ) : Measurable fun z : Ker × Ξ =>
      (z.2, clip J (act W c z.1 fun q => -pin 0 (Y z.2) q)) :=
    measurable_snd.prodMk ((clip_meas J).comp
      (act_comp measurable_fst (mY'.comp measurable_snd) W c))
  rw [Measure.map_map mφ (mo _ _), Measure.map_map mφ (mo _ _)] at h'
  have key (W : Set ℚ) (c : ℚ) : (φ ∘ fun z : Ker × Ξ =>
      (z.2, clip J (act W c z.1 fun q => -pin 0 (Y z.2) q))) =
        fun z => (z.2, clip J (backW W c z.1 (Y z.2))) := by
    ext1 z
    refine Prod.ext rfl (clip_eq fun q hq => ?_)
    have e := act_shift W c z.1 (fun r => -Y z.2 r) (Y z.2 0)
    have e2 : (fun q => -pin 0 (Y z.2) q) = fun r => -Y z.2 r + Y z.2 0 := by
      ext r; simp only [pin]; ring
    simp only [clip, indicator_of_mem hq, e2, e, backW]
    ring
  rw [key, key] at h'
  exact h'

/-- Laws that are close stay close under a measurable map; both maps are given pointwise. -/
lemma TV.push {X X' Y Z : Type*} [MeasurableSpace X] [MeasurableSpace X'] [MeasurableSpace Y]
    [MeasurableSpace Z] {μ : Measure X} {ν : Measure X'} {f : X → Y} {f' : X' → Y} {δ : ℝ}
    (h : TV δ (μ.map f) (ν.map f')) (mf : Measurable f) (mf' : Measurable f') {φ : Y → Z}
    (mφ : Measurable φ) {F : X → Z} {F' : X' → Z} (hF : ∀ x, F x = φ (f x))
    (hF' : ∀ x, F' x = φ (f' x)) : TV δ (μ.map F) (ν.map F') := by
  have e : F = φ ∘ f := funext hF
  have e' : F' = φ ∘ f' := funext hF'
  have := h.map mφ
  rwa [Measure.map_map mφ mf, Measure.map_map mφ mf', ← e, ← e'] at this

lemma prod_map_right {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {f : Y → Z}
    (mf : Measurable f) : μ.prod (ν.map f) = (μ.prod ν).map fun z => (z.1, f z.2) := by
  have e := Measure.map_prod_map μ ν measurable_id mf
  rw [Measure.map_id] at e
  exact e

lemma pin_sub (G : Path) (g : ℚ) (W : Set ℚ) (b : ℚ) (k : Ker) (q : ℚ) :
    act W b k (pin g G) q = act W b k G q - G g := congrFun (act_pin W b k G g) q

lemma clip_clip {J J' : Set ℚ} (h : J ⊆ J') (f : Path) : clip J (clip J' f) = clip J f :=
  clip_eq fun _ hq => indicator_of_mem (h hq) f

lemma clip_on {J : Set ℚ} (f : Path) {q : ℚ} (hq : q ∈ J) : clip J f q = f q :=
  indicator_of_mem hq f

/-- The first hybrid law, off the hole. The data: the pinned input on I, the output of the first
kernel on L and on R₁, the reverse input of that output on R₂. -/
def worldA (κ₁ κ' : Measure Ker) (β : Measure Path) (g : ℚ) (I L R₁ R₂ : Set ℚ) :
    Measure (Path × Path × Path × Path) :=
  (κ'.prod (κ₁.prod β)).map fun z =>
    (clip I (pin g z.2.2), clip L (act univ 0 z.2.1 (pin g z.2.2)),
      clip R₁ (act univ 0 z.2.1 (pin g z.2.2)), clip R₂ (back z.1 (act univ 0 z.2.1 (pin g z.2.2))))

/-- The second law: the input itself, the output of the first kernel on L and of the independent
second kernel on R₁. -/
def worldB (κ₁ κ₂ : Measure Ker) (β : Measure Path) (g : ℚ) (I L R₁ R₂ : Set ℚ) :
    Measure (Path × Path × Path × Path) :=
  (κ₁.prod (κ₂.prod β)).map fun z =>
    (clip I (pin g z.2.2), clip L (act univ 0 z.1 (pin g z.2.2)),
      clip R₁ (act univ 0 z.2.1 (pin g z.2.2)), clip R₂ (pin g z.2.2))

/-- The three pieces without the left output, for a kernel k and a transposed kernel k'. -/
def trio (g : ℚ) (I R₁ R₂ W : Set ℚ) (c : ℚ) (W' : Set ℚ) (c' : ℚ) (z : Ker × Ker × Path) :
    Path × Path × Path :=
  (clip I (pin g z.2.2), clip R₁ (act W c z.1 (pin g z.2.2)),
    clip R₂ (backW W' c' z.2.1 (act W c z.1 (pin g z.2.2))))

lemma trio_meas (g : ℚ) (I R₁ R₂ W : Set ℚ) (c : ℚ) (W' : Set ℚ) (c' : ℚ) :
    Measurable (trio g I R₁ R₂ W c W' c') := by unfold trio; fun_prop

/-- The left output joined to the other three pieces. -/
def join (L W : Set ℚ) (c : ℚ) (z : Ker × Path × Path × Path) : Path × Path × Path × Path :=
  (z.2.1, clip L (act W c z.1 z.2.1), z.2.2.1, z.2.2.2)

lemma join_meas (L W : Set ℚ) (c : ℚ) : Measurable (join L W c) := by unfold join; fun_prop

/-- A profile moved by the value of another one. -/
def drop (C : Path) (r : ℝ) : Path := fun q => C q - r

@[fun_prop] lemma drop_comp {α : Type*} [MeasurableSpace α] {f : α → Path} {h : α → ℝ}
    (hf : Measurable f) (hh : Measurable h) : Measurable fun a => drop (f a) (h a) :=
  measurable_pi_iff.2 fun q => ((measurable_pi_apply q).comp hf).sub hh

lemma drop_act (W : Set ℚ) (c : ℚ) (k : Ker) (G : Path) (g : ℚ) :
    drop (act W c k G) (G g) = act W c k (pin g G) := (act_pin W c k G g).symm

/-- Step 1: the reverse output on the window. -/
lemma Kit.step_one (kit : Kit κ₁ κ₂ κ' β w ρ l m₀ ε) (hε : 0 ≤ ε) (g : ℚ) (I L R₁ : Set ℚ)
    {a b : ℝ} {c : ℚ} (hab : a ≤ b) (hl : b - a ≤ l) (hc : (c : ℝ) ∈ Icc (a - ρ) (b + ρ)) :
    TV ε (worldA κ₁ κ' β g I L R₁ (rats (Icc a b))) ((κ'.prod (κ₁.prod β)).map fun z =>
      (clip I (pin g z.2.2), clip L (act univ 0 z.2.1 (pin g z.2.2)),
        clip R₁ (act univ 0 z.2.1 (pin g z.2.2)),
        clip (rats (Icc a b)) (backW (rats (Icc (a - ρ) (b + ρ))) c z.1
          (act univ 0 z.2.1 (pin g z.2.2))))) := by
  have mY : Measurable fun x : Ker × Path => act univ 0 x.1 (pin g x.2) := by fun_prop
  have law : (κ₁.prod β).map (fun x => pin 0 (act univ 0 x.1 (pin g x.2))) = β := by
    refine Eq.trans (congrArg (fun f => (κ₁.prod β).map f) ?_) kit.still₁
    ext x q
    simp only [act_pin, pin]
    ring
  refine (kit.back_window hε mY law hab hl hc).push (φ := fun x =>
    (clip I (pin g x.1.2), clip L (act univ 0 x.1.1 (pin g x.1.2)),
      clip R₁ (act univ 0 x.1.1 (pin g x.1.2)), x.2)) ?_ ?_ ?_ (fun _ => rfl) fun _ => rfl
  · unfold back; fun_prop
  · fun_prop
  · fun_prop

/-- Step 2: independent copies of the first kernel on the two sides. -/
lemma Kit.step_two (kit : Kit κ₁ κ₂ κ' β w ρ l m₀ ε) (hε : 0 ≤ ε) (g : ℚ) {I R₁ R₂ W₂ : Set ℚ}
    {a b a' b' : ℝ} {c c' c₂ : ℚ} (hab : a ≤ b) (hl : b - a ≤ l) (hab' : a' ≤ b')
    (hl' : b' - a' ≤ l) (gap : b + ρ < a' - ρ) (hc : (c : ℝ) ∈ Icc (a - ρ) (b + ρ))
    (hc' : (c' : ℝ) ∈ Icc (a' - ρ) (b' + ρ)) (hW : rats (Icc (a - ρ) (b + ρ)) ⊆ I)
    (h₁ : R₁ ⊆ rats (Icc a' b')) (h₂ : W₂ ⊆ rats (Icc a' b')) (hc₂ : c₂ ∈ W₂) :
    TV ε ((κ'.prod (κ₁.prod β)).map fun z =>
      (clip I (pin g z.2.2), clip (rats (Icc a b)) (act univ 0 z.2.1 (pin g z.2.2)),
        clip R₁ (act univ 0 z.2.1 (pin g z.2.2)),
        clip R₂ (backW W₂ c₂ z.1 (act univ 0 z.2.1 (pin g z.2.2)))))
      ((κ₁.prod ((κ₁.prod (κ'.prod β)).map (trio g I R₁ R₂ (rats (Icc (a' - ρ) (b' + ρ))) c'
        W₂ c₂))).map (join (rats (Icc a b)) (rats (Icc (a - ρ) (b + ρ))) c)) := by
  have lawG : (κ'.prod β).map (fun x => x.2) = β :=
    (measurePreserving_snd (μ := κ') (ν := β)).map_eq
  have h := kit.first.split (by norm_num) hε measurable_snd lawG hab hl hab' hl' gap hc hc'
  have e1 := perm_left κ' κ₁ β (g := fun z : Ker × Ker × Path =>
    (clip I (pin g z.2.2), clip (rats (Icc a b)) (act univ 0 z.1 (pin g z.2.2)),
        clip R₁ (act univ 0 z.1 (pin g z.2.2)),
        clip R₂ (backW W₂ c₂ z.2.1 (act univ 0 z.1 (pin g z.2.2))))) (by fun_prop)
  have e2 := perm_assoc κ₁ κ₁ (κ'.prod β) (g := fun z : Ker × Ker × Ker × Path =>
    join (rats (Icc a b)) (rats (Icc (a - ρ) (b + ρ))) c
      (z.1, trio g I R₁ R₂ (rats (Icc (a' - ρ) (b' + ρ))) c' W₂ c₂ z.2))
    ((join_meas _ _ _).comp (measurable_fst.prodMk ((trio_meas _ _ _ _ _ _ _ _).comp
      measurable_snd)))
  have mt : Measurable fun z : Ker × Ker × Ker × Path =>
      (z.1, trio g I R₁ R₂ (rats (Icc (a' - ρ) (b' + ρ))) c' W₂ c₂ z.2) :=
    measurable_fst.prodMk ((trio_meas _ _ _ _ _ _ _ _).comp measurable_snd)
  rw [prod_map_right _ _ (trio_meas _ _ _ _ _ _ _ _), Measure.map_map (join_meas _ _ _) mt]
  refine Eq.mpr (congrArg₂ (TV ε) e1 e2.symm) ?_
  have ma (k : Ker) (G : Path) (W : Set ℚ) (d : ℚ) {J J' : Set ℚ} (hJ : J ⊆ J') :
      clip J (act W d k (pin g G)) = clip J (drop (clip J' (act W d k G)) (G g)) :=
    clip_eq fun q hq => by rw [drop, clip_on _ (hJ hq), pin_sub]
  have mb (k' k : Ker) (G : Path) (W : Set ℚ) (d : ℚ) :
      backW W₂ c₂ k' (act W d k (pin g G)) =
        backW W₂ c₂ k' (drop (clip (rats (Icc a' b')) (act W d k G)) (G g)) :=
    backW_congr hc₂ k' fun q hq => by rw [drop, clip_on _ (h₂ hq), pin_sub]
  refine h.push (φ := fun x : (Ker × Path) × Path × Path =>
    (clip I (pin g x.1.2), clip (rats (Icc a b)) (drop x.2.1 (x.1.2 g)),
      clip R₁ (drop x.2.2 (x.1.2 g)), clip R₂ (backW W₂ c₂ x.1.1 (drop x.2.2 (x.1.2 g)))))
      (by fun_prop) (by fun_prop) (by fun_prop) (fun x => ?_) fun x => ?_
  · refine Prod.ext rfl (Prod.ext (ma _ _ _ _ subset_rfl) (Prod.ext (ma _ _ _ _ h₁) ?_))
    exact congrArg (clip R₂) (mb _ _ _ _ _)
  · refine Prod.ext rfl (Prod.ext ?_ (Prod.ext (ma _ _ _ _ h₁) ?_))
    · refine Eq.trans ?_ (ma _ _ _ _ subset_rfl)
      exact congrArg (clip _) (act_congr hc _ fun q hq => clip_on _ (hW hq))
    · exact congrArg (clip R₂) (mb _ _ _ _ _)

/-- Step 3: the right copy on the whole line again. -/
lemma Kit.step_three (kit : Kit κ₁ κ₂ κ' β w ρ l m₀ ε) (hε : 0 ≤ ε) (g : ℚ) {I R₁ R₂ W₂ : Set ℚ}
    {a b : ℝ} {c c₂ : ℚ} (hab : a ≤ b) (hl : b - a ≤ l) (hc : (c : ℝ) ∈ Icc (a - ρ) (b + ρ))
    (h₁ : R₁ ⊆ rats (Icc a b)) (h₂ : W₂ ⊆ rats (Icc a b)) (hc₂ : c₂ ∈ W₂) :
    TV ε ((κ₁.prod (κ'.prod β)).map (trio g I R₁ R₂ (rats (Icc (a - ρ) (b + ρ))) c W₂ c₂))
      ((κ₁.prod (κ'.prod β)).map (trio g I R₁ R₂ univ 0 W₂ c₂)) := by
  have lawG : (κ'.prod β).map (fun x => x.2) = β :=
    (measurePreserving_snd (μ := κ') (ν := β)).map_eq
  have h := (kit.first.window (by norm_num) hε measurable_snd lawG hab hl hc).symm
  have key (W : Set ℚ) (d : ℚ) (x : Ker × Ker × Path) : trio g I R₁ R₂ W d W₂ c₂ x =
      (clip I (pin g x.2.2), clip R₁ (drop (clip (rats (Icc a b)) (act W d x.1 x.2.2)) (x.2.2 g)),
        clip R₂ (backW W₂ c₂ x.2.1
          (drop (clip (rats (Icc a b)) (act W d x.1 x.2.2)) (x.2.2 g)))) := by
    refine Prod.ext rfl (Prod.ext (clip_eq fun q hq => ?_) (congrArg (clip R₂)
      (backW_congr hc₂ _ fun q hq => ?_)))
    · rw [drop, clip_on _ (h₁ hq), pin_sub]
    · rw [drop, clip_on _ (h₂ hq), pin_sub]
  exact h.push (φ := fun x : (Ker × Path) × Path =>
    (clip I (pin g x.1.2), clip R₁ (drop x.2 (x.1.2 g)),
      clip R₂ (backW W₂ c₂ x.1.1 (drop x.2 (x.1.2 g))))) (by fun_prop) (by fun_prop) (by fun_prop)
    (key _ _) (key _ _)

/-- Step 4: the statement on the levels replaces the first kernel by the second. -/
lemma Kit.step_four (kit : Kit κ₁ κ₂ κ' β w ρ l m₀ ε) {g : ℚ} {R₁ R₂ W₂ : Set ℚ}
    {a u e : ℝ} {c₂ : ℚ} (ha : -m₀ ≤ a) (hg : a ≤ g) (hu : g ≤ u) (hue : u + w ≤ e) (he : e ≤ m₀)
    (h₁ : R₁ ⊆ rats (Icc (u + w) e)) (h₂ : W₂ ⊆ rats (Icc (u + w) e)) (hc₂ : c₂ ∈ W₂) :
    TV ε ((κ₁.prod (κ'.prod β)).map (trio g (rats (Icc a u)) R₁ R₂ univ 0 W₂ c₂))
      ((κ₂.prod (κ'.prod β)).map (trio g (rats (Icc a u)) R₁ R₂ univ 0 W₂ c₂)) := by
  have m : Measurable fun z : Ker × Path => (clip (rats (Icc a u)) (pin g z.2),
      clip (rats (Icc (u + w) e)) (act univ 0 z.1 (pin g z.2))) := by fun_prop
  have h := (kit.level a u e g ha hg hu hue he).prod_left κ'
  rw [prod_map_right _ _ m, prod_map_right _ _ m] at h
  have key (x : Ker × Ker × Path) : trio g (rats (Icc a u)) R₁ R₂ univ 0 W₂ c₂
      (x.2.1, x.1, x.2.2) = (clip (rats (Icc a u)) (pin g x.2.2),
        clip R₁ (clip (rats (Icc (u + w) e)) (act univ 0 x.2.1 (pin g x.2.2))),
        clip R₂ (backW W₂ c₂ x.1
          (clip (rats (Icc (u + w) e)) (act univ 0 x.2.1 (pin g x.2.2))))) :=
    Prod.ext rfl (Prod.ext (clip_clip h₁ _).symm (congrArg (clip R₂)
      (backW_congr hc₂ _ fun q hq => (clip_on _ (h₂ hq)).symm)))
  rw [← perm_left κ' κ₁ β (trio_meas _ _ _ _ _ _ _ _),
    ← perm_left κ' κ₂ β (trio_meas _ _ _ _ _ _ _ _)]
  exact h.push (φ := fun x : Ker × Path × Path =>
    (x.2.1, clip R₁ x.2.2, clip R₂ (backW W₂ c₂ x.1 x.2.2))) (by fun_prop) (by fun_prop)
    (by fun_prop) key key

/-- Step 5: the reverse output on the whole line again. -/
lemma Kit.step_five (kit : Kit κ₁ κ₂ κ' β w ρ l m₀ ε) (hε : 0 ≤ ε) (g : ℚ) (I R₁ : Set ℚ)
    {a b : ℝ} {c : ℚ} (hab : a ≤ b) (hl : b - a ≤ l) (hc : (c : ℝ) ∈ Icc (a - ρ) (b + ρ)) :
    TV ε ((κ₂.prod (κ'.prod β)).map (trio g I R₁ (rats (Icc a b)) univ 0
        (rats (Icc (a - ρ) (b + ρ))) c))
      ((κ₂.prod (κ'.prod β)).map (trio g I R₁ (rats (Icc a b)) univ 0 univ 0)) := by
  have mY : Measurable fun x : Ker × Path => act univ 0 x.1 (pin g x.2) := by fun_prop
  have law : (κ₂.prod β).map (fun x => pin 0 (act univ 0 x.1 (pin g x.2))) = β := by
    refine Eq.trans (congrArg (fun f => (κ₂.prod β).map f) ?_) kit.still₂
    ext x q
    simp only [act_pin, pin]
    ring
  rw [← perm_left κ' κ₂ β (trio_meas _ _ _ _ _ _ _ _),
    ← perm_left κ' κ₂ β (trio_meas _ _ _ _ _ _ _ _)]
  refine (kit.back_window hε mY law hab hl hc).symm.push (φ := fun x =>
    (clip I (pin g x.1.2), clip R₁ (act univ 0 x.1.1 (pin g x.1.2)), x.2)) ?_ ?_ ?_
      (fun _ => rfl) fun _ => rfl
  · fun_prop
  · unfold back; fun_prop
  · fun_prop

/-- The three pieces from a stationary output Y and two reverse profiles A and C. -/
def turn (g : ℚ) (I R₁ R₂ : Set ℚ) (z : Path × Path × Path) : Path × Path × Path :=
  (clip I (pin g z.2.1), clip R₁ (drop z.1 (z.2.1 g)), clip R₂ (drop z.2.2 (z.2.1 g)))

lemma turn_meas (g : ℚ) (I R₁ R₂ : Set ℚ) : Measurable (turn g I R₁ R₂) := by
  unfold turn; fun_prop

lemma turn_congr {g : ℚ} {I : Set ℚ} (hg : g ∈ I) (R₁ : Set ℚ) {R₂ : Set ℚ} (Y : Path)
    {A A' C C' : Path} (hA : ∀ q ∈ I, A q = A' q) (hC : ∀ q ∈ R₂, C q = C' q) :
    turn g I R₁ R₂ (Y, A, C) = turn g I R₁ R₂ (Y, A', C') := by
  refine Prod.ext (clip_eq fun q hq => ?_) (Prod.ext ?_ (clip_eq fun q hq => ?_))
  · simp only [pin, hA q hq, hA g hg]
  · simp only [turn, hA g hg]
  · simp only [drop, hC q hq, hA g hg]

/-- Step 6: the reversible pair turns the second kernel into a second reverse profile. -/
lemma Kit.step_six (kit : Kit κ₁ κ₂ κ' β w ρ l m₀ ε) (g : ℚ) (I R₁ R₂ : Set ℚ) :
    (κ₂.prod (κ'.prod β)).map (trio g I R₁ R₂ univ 0 univ 0) =
      (κ'.prod (κ'.prod β)).map fun z =>
        turn g I R₁ R₂ (z.2.2, back z.2.1 z.2.2, back z.1 z.2.2) := by
  rw [← perm_left κ' κ₂ β (trio_meas _ _ _ _ _ _ _ _)]
  have mp' : Measurable fun z : Ker × Path =>
      (pin 0 (back z.1 z.2), drop z.2 (back z.1 z.2 0)) := by
    have : Measurable fun z : Ker × Path => back z.1 z.2 := by unfold back; fun_prop
    exact (pin_comp this 0).prodMk (drop_comp measurable_snd ((measurable_pi_apply 0).comp this))
  have h := inner_law κ' (κ₂.prod β) (ρ' := κ'.prod β)
    (p := fun z => (z.2, act univ 0 z.1 z.2)) (by fun_prop) mp' kit.pair
    (g := fun x : Ker × Path × Path => (clip I (pin g x.2.1), clip R₁ (drop x.2.2 (x.2.1 g)),
      clip R₂ (backW univ 0 x.1 (drop x.2.2 (x.2.1 g))))) (by fun_prop)
  refine Eq.trans (congrArg (fun f => (κ'.prod (κ₂.prod β)).map f) ?_) (h.trans
    (congrArg (fun f => (κ'.prod (κ'.prod β)).map f) ?_))
  · ext1 z
    simp only [trio, drop_act]
  · ext1 z
    have e (Y : Path) (B : Path) : drop (drop Y (B 0)) (pin 0 B g) = drop Y (B g) := by
      ext q; simp only [drop, pin]; ring
    refine Prod.ext (clip_eq fun q _ => ?_) (Prod.ext ?_ ?_)
    · simp only [pin]; ring
    · simp only [turn, e]
    · simp only [turn, e]
      exact congrArg (clip R₂) (backW_shift univ 0 z.1 z.2.2 _)

/-- Step 7: two independent reverse profiles on two separated intervals are one. -/
lemma Kit.step_seven (kit : Kit κ₁ κ₂ κ' β w ρ l m₀ ε) (hε : 0 ≤ ε) {g : ℚ} (R₁ : Set ℚ)
    {a b a' b' : ℝ} {c' : ℚ} (hab : a ≤ b) (hl : b - a ≤ l) (hab' : a' ≤ b')
    (hl' : b' - a' ≤ l) (gap : b + ρ < a' - ρ) (hρ : 0 ≤ ρ) (hg : (g : ℝ) ∈ Icc a b)
    (hc' : (c' : ℝ) ∈ Icc (a' - ρ) (b' + ρ)) :
    TV (3 * ε) ((κ'.prod (κ'.prod β)).map fun z => turn g (rats (Icc a b)) R₁
        (rats (Icc a' b')) (z.2.2, back z.2.1 z.2.2, back z.1 z.2.2))
      ((κ'.prod β).map fun z => turn g (rats (Icc a b)) R₁ (rats (Icc a' b'))
        (z.2, back z.1 z.2, back z.1 z.2)) := by
  have hc : (g : ℝ) ∈ Icc (a - ρ) (b + ρ) := ⟨by linarith [hg.1], by linarith [hg.2]⟩
  have hgI : g ∈ rats (Icc a b) := hg
  set I := rats (Icc a b)
  set R₂ := rats (Icc a' b')
  set W := rats (Icc (a - ρ) (b + ρ))
  set W' := rats (Icc (a' - ρ) (b' + ρ))
  have lawG : (κ'.prod β).map (fun x => pin 0 x.2) = β := by
    have h0 : β.map (pin 0) = β := by
      have m : Measurable fun z : Ker × Path => act univ 0 z.1 z.2 := by fun_prop
      have := congrArg (Measure.map (pin 0)) kit.still₁
      rw [Measure.map_map (pin_meas 0) (pin_comp m 0)] at this
      refine Eq.trans this.symm (Eq.trans (congrArg (fun f => (κ₁.prod β).map f) ?_) kit.still₁)
      ext z q
      simp only [comp_apply, pin]
      ring
    have e : (κ'.prod β).map (fun x => x.2) = β :=
      (measurePreserving_snd (μ := κ') (ν := β)).map_eq
    have := congrArg (Measure.map (pin 0)) e
    rw [Measure.map_map (pin_meas 0) measurable_snd, h0] at this
    exact this
  have mb : Measurable fun z : Ker × Path => back z.1 z.2 := by unfold back; fun_prop
  -- the profile on R₂ on its window
  have s1 : TV ε ((κ'.prod (κ'.prod β)).map fun z => turn g I R₁ R₂
        (z.2.2, back z.2.1 z.2.2, back z.1 z.2.2))
      ((κ'.prod (κ'.prod β)).map fun z => turn g I R₁ R₂
        (z.2.2, back z.2.1 z.2.2, backW W' c' z.1 z.2.2)) := by
    refine (kit.back_window hε measurable_snd lawG hab' hl' hc').push (φ := fun x =>
      turn g I R₁ R₂ (x.1.2, back x.1.1 x.1.2, x.2)) ?_ ?_ ?_ ?_ ?_
    · unfold back; fun_prop
    · fun_prop
    · exact (turn_meas _ _ _ _).comp (by unfold back; fun_prop)
    · exact fun x => turn_congr hgI R₁ _ (fun _ _ => rfl) fun q hq => (clip_on _ hq).symm
    · exact fun x => turn_congr hgI R₁ _ (fun _ _ => rfl) fun q hq => (clip_on _ hq).symm
  -- the profile on I on its window
  have s2 : TV ε ((κ'.prod (κ'.prod β)).map fun z => turn g I R₁ R₂
        (z.2.2, back z.2.1 z.2.2, backW W' c' z.1 z.2.2))
      ((κ'.prod (κ'.prod β)).map fun z => turn g I R₁ R₂
        (z.2.2, backW W g z.1 z.2.2, backW W' c' z.2.1 z.2.2)) := by
    rw [← perm_left κ' κ' β (g := fun z : Ker × Ker × Path => turn g I R₁ R₂
        (z.2.2, backW W g z.1 z.2.2, backW W' c' z.2.1 z.2.2))
        ((turn_meas _ _ _ _).comp (by fun_prop)),
      perm_left κ' κ' β (g := fun z : Ker × Ker × Path => turn g I R₁ R₂
        (z.2.2, back z.1 z.2.2, backW W' c' z.2.1 z.2.2))
        ((turn_meas _ _ _ _).comp (by unfold back; fun_prop)),
      perm_left κ' κ' β (g := fun z : Ker × Ker × Path => turn g I R₁ R₂
        (z.2.2, backW W g z.1 z.2.2, backW W' c' z.2.1 z.2.2))
        ((turn_meas _ _ _ _).comp (by fun_prop))]
    refine (kit.back_window hε measurable_snd lawG hab hl hc).push (φ := fun x =>
      turn g I R₁ R₂ (x.1.2, x.2, backW W' c' x.1.1 x.1.2)) ?_ ?_ ?_ ?_ ?_
    · unfold back; fun_prop
    · fun_prop
    · exact (turn_meas _ _ _ _).comp (by fun_prop)
    · exact fun x => turn_congr hgI R₁ _ (fun q hq => (clip_on _ hq).symm) fun _ _ => rfl
    · exact fun x => turn_congr hgI R₁ _ (fun q hq => (clip_on _ hq).symm) fun _ _ => rfl
  -- one kernel
  have s3 : TV ε ((κ'.prod (κ'.prod β)).map fun z => turn g I R₁ R₂
        (z.2.2, backW W g z.1 z.2.2, backW W' c' z.2.1 z.2.2))
      ((κ'.prod β).map fun z => turn g I R₁ R₂ (z.2, back z.1 z.2, back z.1 z.2)) := by
    have h := (kit.reverse.split le_rfl hε neg_meas kit.sign hab hl hab' hl' gap hc hc').symm
    rw [← perm_assoc κ' κ' β (g := fun z : Ker × Ker × Path => turn g I R₁ R₂
        (z.2.2, backW W g z.1 z.2.2, backW W' c' z.2.1 z.2.2))
        ((turn_meas _ _ _ _).comp (by fun_prop))]
    have mn {α : Type} [MeasurableSpace α] {f : α → Path} (hf : Measurable f) :
        Measurable fun a => (fun q => -f a q : Path) := neg_meas.comp hf
    refine h.push (φ := fun x => turn g I R₁ R₂ (x.1, fun q => -x.2.1 q, fun q => -x.2.2 q))
      ?_ ?_ ?_ ?_ ?_
    · exact measurable_snd.prodMk ((clip_comp (act_comp (measurable_fst.comp measurable_fst)
        (mn measurable_snd) _ _) _).prodMk (clip_comp (act_comp (measurable_snd.comp
          measurable_fst) (mn measurable_snd) _ _) _))
    · exact measurable_snd.prodMk ((clip_comp (act_comp measurable_fst
        (mn measurable_snd) _ _) _).prodMk (clip_comp (act_comp measurable_fst
          (mn measurable_snd) _ _) _))
    · exact (turn_meas _ _ _ _).comp (measurable_fst.prodMk
        ((mn (measurable_fst.comp measurable_snd)).prodMk
          (mn (measurable_snd.comp measurable_snd))))
    all_goals
      exact fun x => turn_congr hgI R₁ _ (fun q hq => congrArg Neg.neg (clip_on _ hq).symm)
        fun q hq => congrArg Neg.neg (clip_on _ hq).symm
  exact ((s1.trans s2).trans s3).mono (by linarith)

/-- The target of the right side: the second kernel and the input itself. -/
def rightTarget (κ₂ : Measure Ker) (β : Measure Path) (g : ℚ) (I R₁ R₂ : Set ℚ) :
    Measure (Path × Path × Path) :=
  (κ₂.prod β).map fun z => (clip I (pin g z.2), clip R₁ (act univ 0 z.1 (pin g z.2)),
    clip R₂ (pin g z.2))

instance (g : ℚ) (I R₁ R₂ : Set ℚ) : IsProbabilityMeasure (rightTarget κ₂ β g I R₁ R₂) := by
  unfold rightTarget; infer_instance

instance (g : ℚ) (I L R₁ R₂ : Set ℚ) : IsProbabilityMeasure (worldA κ₁ κ' β g I L R₁ R₂) := by
  unfold worldA; infer_instance

instance (g : ℚ) (I L R₁ R₂ : Set ℚ) : IsProbabilityMeasure (worldB κ₁ κ₂ β g I L R₁ R₂) := by
  unfold worldB; infer_instance

/-- Step 8: the reversible pair, read back. -/
lemma Kit.step_eight (kit : Kit κ₁ κ₂ κ' β w ρ l m₀ ε) (g : ℚ) (I R₁ R₂ : Set ℚ) :
    (κ'.prod β).map (fun z => turn g I R₁ R₂ (z.2, back z.1 z.2, back z.1 z.2)) =
      rightTarget κ₂ β g I R₁ R₂ := by
  have mq : Measurable fun x : Path × Path => (clip I (pin g x.1), clip R₁ (drop x.2 (x.1 g)),
      clip R₂ (pin g x.1)) := by fun_prop
  have mp' : Measurable fun z : Ker × Path =>
      (pin 0 (back z.1 z.2), drop z.2 (back z.1 z.2 0)) := by
    have : Measurable fun z : Ker × Path => back z.1 z.2 := by unfold back; fun_prop
    exact (pin_comp this 0).prodMk (drop_comp measurable_snd ((measurable_pi_apply 0).comp this))
  have h := congrArg (Measure.map fun x : Path × Path => (clip I (pin g x.1),
    clip R₁ (drop x.2 (x.1 g)), clip R₂ (pin g x.1))) kit.pair
  rw [Measure.map_map mq (by fun_prop)] at h
  have h' := h.trans (Measure.map_map mq mp')
  have pp (B : Path) : pin g (pin 0 B) = pin g B := by ext q; simp only [pin]; ring
  refine Eq.trans (congrArg (fun f => (κ'.prod β).map f) ?_) (h'.symm.trans
    (congrArg (fun f => (κ₂.prod β).map f) ?_))
  · ext1 z
    refine Prod.ext ?_ (Prod.ext (clip_eq fun q _ => ?_) ?_)
    · simp only [turn, comp_apply, pp]
    · simp only [drop, pin]; ring
    · simp only [turn, comp_apply, pp]; rfl
  · ext1 z
    simp only [comp_apply, drop_act]

/-- Step 9: the left output on the whole line again. -/
lemma Kit.step_nine (kit : Kit κ₁ κ₂ κ' β w ρ l m₀ ε) (hε : 0 ≤ ε) (g : ℚ) {I : Set ℚ}
    (R₁ R₂ : Set ℚ) {a b : ℝ} {c : ℚ} (hab : a ≤ b) (hl : b - a ≤ l)
    (hc : (c : ℝ) ∈ Icc (a - ρ) (b + ρ)) (hW : rats (Icc (a - ρ) (b + ρ)) ⊆ I) :
    TV ε ((κ₁.prod (rightTarget κ₂ β g I R₁ R₂)).map
        (join (rats (Icc a b)) (rats (Icc (a - ρ) (b + ρ))) c))
      (worldB κ₁ κ₂ β g I (rats (Icc a b)) R₁ R₂) := by
  have lawG : (κ₂.prod β).map (fun x => x.2) = β :=
    (measurePreserving_snd (μ := κ₂) (ν := β)).map_eq
  have h := (kit.first.window (by norm_num) hε measurable_snd lawG hab hl hc).symm
  rw [rightTarget, prod_map_right _ _ (by fun_prop),
    Measure.map_map (join_meas _ _ _) (by fun_prop)]
  have key (W : Set ℚ) (d : ℚ) (k : Ker) (H : Path) : clip (rats (Icc a b)) (act W d k (pin g H)) =
      clip (rats (Icc a b)) (drop (clip (rats (Icc a b)) (act W d k H)) (H g)) :=
    clip_eq fun q hq => by rw [drop, clip_on _ hq, pin_sub]
  refine h.push (φ := fun x : (Ker × Path) × Path =>
    (clip I (pin g x.1.2), clip (rats (Icc a b)) (drop x.2 (x.1.2 g)),
      clip R₁ (act univ 0 x.1.1 (pin g x.1.2)), clip R₂ (pin g x.1.2))) (by fun_prop)
      (by fun_prop) (by fun_prop) (fun x => ?_) fun x => ?_
  · refine Prod.ext rfl (Prod.ext (Eq.trans ?_ (key _ _ _ _)) rfl)
    exact congrArg (clip _) (act_congr hc _ fun q hq => clip_on _ (hW hq))
  · exact Prod.ext rfl (Prod.ext (key _ _ _ _) rfl)

/-- **The hybrid law.** -/
theorem Kit.hybrid (kit : Kit κ₁ κ₂ κ' β w ρ l m₀ ε) (hε : 0 ≤ ε) (hρ : 0 < ρ) (hw : 4 * ρ ≤ w)
    {a z u e : ℝ} {g : ℚ} (hu : z ≤ u) (hu' : u ≤ z + w) (ha : -m₀ ≤ a) (he : e + w ≤ m₀)
    (hg : (g : ℝ) ∈ Icc a (z - 3 * w)) (haz : a + w ≤ z - 3 * w) (hz : z + 5 * w ≤ e)
    (hl : e + w - a ≤ l) :
    TV (9 * ε)
      (worldA κ₁ κ' β g (rats (Icc a u)) (rats (Icc (a + w) (z - 3 * w)))
        (rats (Icc (z + 5 * w) e)) (rats (Icc (u + 2 * w) e)))
      (worldB κ₁ κ₂ β g (rats (Icc a u)) (rats (Icc (a + w) (z - 3 * w)))
        (rats (Icc (z + 5 * w) e)) (rats (Icc (u + 2 * w) e))) := by
  have w0 : 0 < w := by linarith
  obtain ⟨cL, hL1, hL2⟩ := exists_rat_btwn (show a + w - ρ < z - 3 * w + ρ by linarith)
  obtain ⟨cR, hR1, hR2⟩ := exists_rat_btwn (show u + w - ρ < e + w + ρ by linarith)
  obtain ⟨c₂, h21, h22⟩ := exists_rat_btwn (show u + 2 * w - ρ < e + ρ by linarith)
  have hcL : (cL : ℝ) ∈ Icc (a + w - ρ) (z - 3 * w + ρ) := ⟨hL1.le, hL2.le⟩
  have hcR : (cR : ℝ) ∈ Icc (u + w - ρ) (e + w + ρ) := ⟨hR1.le, hR2.le⟩
  have hc₂ : (c₂ : ℝ) ∈ Icc (u + 2 * w - ρ) (e + ρ) := ⟨h21.le, h22.le⟩
  have WLI : rats (Icc (a + w - ρ) (z - 3 * w + ρ)) ⊆ rats (Icc a u) :=
    fun q hq => ⟨by linarith [hq.1], by linarith [hq.2]⟩
  have W₂R : rats (Icc (u + 2 * w - ρ) (e + ρ)) ⊆ rats (Icc (u + w) (e + w)) :=
    fun q hq => ⟨by linarith [hq.1], by linarith [hq.2]⟩
  have R₁R : rats (Icc (z + 5 * w) e) ⊆ rats (Icc (u + w) (e + w)) :=
    fun q hq => ⟨by linarith [hq.1], by linarith [hq.2]⟩
  have t1 := kit.step_one hε g (rats (Icc a u)) (rats (Icc (a + w) (z - 3 * w)))
    (rats (Icc (z + 5 * w) e)) (show u + 2 * w ≤ e by linarith) (by linarith) hc₂
  have t2 := kit.step_two (R₂ := rats (Icc (u + 2 * w) e)) hε g haz (by linarith)
    (show u + w ≤ e + w by linarith) (by linarith) (by linarith) hcL hcR WLI R₁R W₂R hc₂
  have t3 := kit.step_three (I := rats (Icc a u)) (R₂ := rats (Icc (u + 2 * w) e)) hε g
    (show u + w ≤ e + w by linarith) (by linarith) hcR R₁R W₂R hc₂
  have t4 := kit.step_four (R₂ := rats (Icc (u + 2 * w) e)) ha hg.1
    (show (g : ℝ) ≤ u by linarith [hg.2]) (show u + w ≤ e + w by linarith) he R₁R W₂R hc₂
  have t5 := kit.step_five hε g (rats (Icc a u)) (rats (Icc (z + 5 * w) e))
    (show u + 2 * w ≤ e by linarith) (by linarith) hc₂
  have t7 := kit.step_seven hε (g := g) (rats (Icc (z + 5 * w) e)) (show a ≤ u by linarith)
    (by linarith) (show u + 2 * w ≤ e by linarith) (by linarith) (by linarith) hρ.le
    ⟨hg.1, by linarith [hg.2]⟩ hc₂
  rw [← kit.step_six, kit.step_eight] at t7
  have t9 := kit.step_nine hε g (rats (Icc (z + 5 * w) e)) (rats (Icc (u + 2 * w) e)) haz
    (by linarith) hcL WLI
  have mid := (((t3.trans t4).trans t5).trans t7)
  have t := (mid.prod_left κ₁).map (join_meas (rats (Icc (a + w) (z - 3 * w)))
    (rats (Icc (a + w - ρ) (z - 3 * w + ρ))) cL)
  exact (((t1.trans t2).trans t).trans t9).mono (by linarith)

end Chain

end TetrominoDeposition.Goe.Jump
