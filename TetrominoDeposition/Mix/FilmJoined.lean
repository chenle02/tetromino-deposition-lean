/-
Le Chen. L:mix-repeat, from one copy of the clocks to the film. The event `joinedIn` of the
statement, for one copy of the clocks read backwards, is the event `Shells.JoinedIn` of the
film over the window that ends at the time -e / α. The cost of the film is the sticky cost
divided by d. The equivalence holds unless a launch falls on an end of the window, so almost
surely. Book, Chapter 19.
-/
module

public import TetrominoDeposition.Mix.FilmPaths
public import TetrominoDeposition.Mix.LossTests
public import TetrominoDeposition.Shells.Repeat.Bead
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open MeasureTheory Set Function

namespace TetrominoDeposition.Mix.Repeated

open Graphical
open Ages (Diagram)
open Shells Shells.PassageAgreement
open Shells.Variables (cut_endpoints cut_cut)
open Shells.CuttingPlanarity (cutting site_initial)

section Layers

variable {n : Counts} {b : Cell.Bits} {u : Cell.RecordZ} {a c : Layer} {R F : Time} {p : History}

lemma pre_or_post (ha : IsLayer none a) (t : Time) : a ≤ pre t ∨ post t ≤ a := by
  rcases ha with e | e | e
  · rw [e]
    rcases le_or_gt (time a) (-(t:ℝ)) with h | h
    · exact .inl (Shells.Repeat.before_mono h)
    · exact .inr (after_le_before.2 h)
  · rw [e]
    rcases lt_or_ge (time a) (-(t:ℝ)) with h | h
    · exact .inl (after_le_before.2 h)
    · refine .inr (Prod.Lex.toLex_le_toLex.2 ?_)
      rcases h.lt_or_eq with h | h
      · exact .inl h
      · exact .inr ⟨h, le_rfl⟩
  · exact absurd rfl e.1

lemma not_both {t : Time} (h₁ : a ≤ pre t) (h₂ : post t ≤ a) : False :=
  ((pre_lt_post t).trans_le (h₂.trans h₁)).false

/-- A layer at the time -T that comes before the launches at -T exactly when Q holds. -/
lemma cut_layer (T : Time) (Q : Prop) : ∃ a : Layer, (a = pre T ∨ a = post T) ∧
    (∀ t, a ≤ pre t ↔ t < T ∨ t = T ∧ Q) ∧ ∀ t, post t ≤ a ↔ T < t ∨ t = T ∧ ¬ Q := by
  by_cases h : Q
  · refine ⟨pre T, .inl rfl, fun t => ?_, fun t => ?_⟩
    · rw [pre_le_pre, le_iff_lt_or_eq]; simp [h]
    · rw [post_le_pre]; simp [h]
  · refine ⟨post T, .inr rfl, fun t => ?_, fun t => ?_⟩
    · rw [post_le_pre]; simp [h]
    · rw [post_le_post, le_iff_lt_or_eq]; simp [h, eq_comm]

/-- The three pieces of a path that is cut at two layers. -/
lemma pieces (hn : regular n) (hp : p.Across (axis n b u) none (pre F) (pre R))
    (oa : p.On none a) (oc : p.On none c) (hac : a ≤ c) {F' R' : Time}
    (ha : a = pre F' ∨ a = post F') (hc : c = pre R' ∨ c = post R') :
    Steps n b F' (span (pre F) a) (p.restrict (pre F) a).word p.start (p.site a)
      (p.restrict (pre F) a).reward ∧
    Steps n b R' (span a c) (p.restrict a c).word (p.site a) (p.site c) (p.restrict a c).reward ∧
    Steps n b R (span c (pre R)) (p.restrict c (pre R)).word (p.site c) p.finish
      (p.restrict c (pre R)).reward ∧
    p.word = (p.restrict (pre F) a).word ++
      ((p.restrict a c).word ++ (p.restrict c (pre R)).word) := by
  have hcut := cutting (axis n b u)
  have h₁ : pre F ≤ a := hp.2.1.symm.trans_le oa.2.1
  have h₂ : c ≤ pre R := oc.2.2.trans_eq hp.2.2
  have o₁ : p.On none (pre F) := ⟨pre_layer F, hp.2.1.le, oa.2.2.trans' h₁⟩
  have o₂ : p.On none (pre R) := ⟨pre_layer R, oc.2.1.trans h₂, hp.2.2.ge⟩
  have e₁ : p.site (pre F) = p.start := by rw [← hp.2.1]; exact site_initial hp.1
  have e₂ : p.site (pre R) = p.finish := by rw [← hp.2.2]; rfl
  have k₁ := cut_endpoints hcut hp.1 o₁ oa h₁
  have k₂ := cut_endpoints hcut hp.1 oa oc hac
  have k₃ := cut_endpoints hcut hp.1 oc o₂ h₂
  have k₄ := cut_endpoints hcut hp.1 oa o₂ (hac.trans h₂)
  have s₁ := steps_of_path hn k₁.1 ha
  have s₂ := steps_of_path hn k₂.1 hc
  have s₃ := steps_of_path hn k₃.1 (.inl rfl)
  rw [k₁.2.1, k₁.2.2, e₁] at s₁
  rw [k₂.2.1, k₂.2.2] at s₂
  rw [k₃.2.1, k₃.2.2, e₂] at s₃
  refine ⟨s₁, s₂, s₃, ?_⟩
  have j₁ := hcut.2.1 p none hp.1 _ oa
  have j₂ := hcut.2.1 (p.restrict a (pre R)) none k₄.1.1 c ⟨oc.1, hac, h₂⟩
  rw [hp.2.1, hp.2.2] at j₁
  have e₃ : (p.restrict a (pre R)).restrict a c = p.restrict a c :=
    cut_cut hcut hp.1 oa o₂ le_rfl hac h₂
  have e₄ : (p.restrict a (pre R)).restrict c (pre R) = p.restrict c (pre R) :=
    cut_cut hcut hp.1 oa o₂ hac h₂ le_rfl
  change ((p.restrict a (pre R)).restrict a c).join ((p.restrict a (pre R)).restrict c (pre R)) = _
    at j₂
  rw [e₃, e₄] at j₂
  have w₁ : p.word = (p.restrict (pre F) a).word ++ (p.restrict a (pre R)).word := by
    conv_lhs => rw [← j₁]
    exact word_join _ _
  have w₂ : (p.restrict a (pre R)).word = (p.restrict a c).word ++ (p.restrict c (pre R)).word := by
    conv_lhs => rw [← j₂]
    exact word_join _ _
  rw [w₁, w₂]

lemma cost_empty (p : History) (a : Layer) (v : ℝ) : (p.restrict a a).cost v = 0 := by
  have : (p.restrict a a).steps = [] := List.filter_eq_nil_iff.2 fun d _ h =>
    ((of_decide_eq_true h).1.trans_le (of_decide_eq_true h).2).false
  rw [History.cost, History.duration, History.reward, this]
  simp [History.restrict]

end Layers

section OneDiagram

variable {S : Type*} [MeasurableSpace S] (X : Diagram S)

/-- The number of launches per unit of time, the speed of the film. -/
def launchSpeed : ℝ := Cell.velocity X.law X.N (Cell.marks ∘ X.B) 0

variable {X} {r f K : ℝ} {U W J : Set ℤ} {ω : S} {u : Cell.RecordZ}

lemma physical_coe (hr : 0 ≤ r) : (X.physical r : ℝ) = r / X.α :=
  Real.coe_toNNReal _ (div_nonneg hr X.pos.le)

lemma physical_le (hrf : r ≤ f) : X.physical r ≤ X.physical f :=
  Real.toNNReal_le_toNNReal (div_le_div_of_nonneg_right hrf X.pos.le)

lemma physical_back (T : Time) : X.physical (X.α * T) = T := by
  rw [Diagram.physical, mul_div_cancel_left₀ _ X.pos.ne', Real.toNNReal_coe]

lemma cost_scale (t : ℝ) (q : ℤ) : X.d * (launchSpeed X * (t / X.α) - q) = pathCost X t q := by
  have hd : 0 < X.d := Real.sqrt_pos.2 X.pos
  have hα : (X.α : ℝ) = X.d * X.d := (Real.mul_self_sqrt X.pos.le).symm
  have := hd.ne'
  simp only [pathCost, Diagram.speed, zero_div, launchSpeed, Diagram.drift]
  rw [hα]
  field_simp
  ring

lemma cost_cut {p : History} {a c : Layer} {r' f' : ℝ} (hr : 0 ≤ r') (hf : 0 ≤ f')
    (ha : time a = -(X.physical f' : ℝ)) (hc : time c = -(X.physical r' : ℝ)) :
    X.d * (p.restrict a c).cost (launchSpeed X) =
      pathCost X (f' - r') (p.restrict a c).reward := by
  rw [← cost_scale, History.cost]
  congr 3
  change time c - time a = _
  rw [ha, hc, physical_coe hr, physical_coe hf]
  ring

lemma time_of {a : Layer} {T : Time} (h : a = pre T ∨ a = post T) : time a = -(T:ℝ) := by
  rcases h with rfl | rfl <;> rfl

lemma window_ends (hr : 0 ≤ r) (hrf : r ≤ f) {p : History} {Y : Cell.AxisZ} :
    Diameter.panel (-(X.physical f : ℝ)) ((f - r) / X.α) Y p ↔
      p.Across Y none (pre (X.physical f)) (pre (X.physical r)) := by
  rw [Diameter.panel, show -(X.physical f : ℝ) + (f - r) / X.α = -(X.physical r : ℝ) by
    rw [physical_coe hr, physical_coe (hr.trans hrf)]; ring]

/-- A path of the film gives the paths of one copy, for every reading of the ends. -/
theorem joined_of_film (hn : regular (X.N ω)) (hR : ∀ i, ¬ ring (X.N ω) i (X.physical r))
    (hF : ∀ i, ¬ ring (X.N ω) i (X.physical f)) (hr : 0 ≤ r) (hrf : r ≤ f)
    (h : JoinedIn (launchSpeed X) (-(X.physical f : ℝ)) ((f - r) / X.α) (K / X.d) U W J
      (axis (X.N ω) (X.B ω) u)) : ω ∈ joinedIn X r f U W J K := by
  have hd : 0 < X.d := Real.sqrt_pos.2 X.pos
  obtain ⟨p, hp, hU, hW, hJ, hK, hk⟩ := h
  have hK' : 0 ≤ K := by
    have := mul_nonneg hK hd.le
    rwa [div_mul_cancel₀ _ hd.ne'] at this
  rw [window_ends hr hrf] at hp
  intro w hw
  have whole : Same (X.N ω) (span (pre (X.physical f)) (pre (X.physical r))) w := by
    intro t i ht
    have n₁ : t ≠ X.physical r := fun e => hR i (e ▸ ht)
    have n₂ : t ≠ X.physical f := fun e => hF i (e ▸ ht)
    rw [span, mem_ofPred_eq, pre_le_pre, post_le_pre]
    exact ⟨fun k => hw.1 ⟨k.2, k.1.lt_of_ne n₂⟩,
      fun k => ⟨(hw.2 k).2, (hw.2 k).1.lt_of_ne n₁.symm⟩⟩
  refine ⟨p.start, hU, p.finish, hW, p.word, p.reward,
    (steps_of_path hn hp (.inl rfl)).same whole, (confined_seen hn hp J).1 hJ,
    hK', ?_⟩
  intro r' f' m h₁ h₂ h₃ hm hmw i j q₁ q₂ q₃ c₁ c₂ c₃ e k₁ k₂ k₃
  have hr' : 0 ≤ r' := hr.trans h₁
  have hf' : 0 ≤ f' := hr'.trans h₂
  have l₁ : X.physical r ≤ X.physical r' := physical_le h₁
  have l₂ : X.physical r' ≤ X.physical f' := physical_le h₂
  have l₃ : X.physical f' ≤ X.physical f := physical_le h₃
  by_cases h0 : X.physical r' = X.physical f' ∧ X.physical f' ∉ m
  · have hm0 : ∀ t, t ∉ m := fun t ht => h0.2 (by
      have := hm.2 ht
      rwa [le_antisymm this.2 (h0.1 ▸ this.1)] at ht)
    have e₁ : f' = r' := by
      have := congrArg ((↑) : Time → ℝ) h0.1
      rw [physical_coe hr', physical_coe hf', div_left_inj₀ X.pos.ne'] at this
      exact this.symm
    obtain ⟨z, a₁, a₂, d₁, d₂, g₁, g₂, -, rfl⟩ := k₂
    have z₁ : a₁ = 0 := by
      cases g₁ with
      | stop _ => rfl
      | step hu => exact absurd hu.1 (hm0 _)
    have z₂ : a₂ = 0 := by
      cases g₂ with
      | stop _ => rfl
      | step hu => exact absurd hu.1 (hm0 _)
    rw [e₁, z₁, z₂]
    simpa [pathCost] using hK'
  obtain ⟨a, ha, a₁, a₂⟩ := cut_layer (X.physical f') (X.physical f' ∈ m)
  obtain ⟨c, hc, b₁, b₂⟩ := cut_layer (X.physical r')
    (¬ (X.physical r' ∈ m ∧ X.physical r < X.physical r'))
  have p₁ : pre (X.physical f') ≤ a := by
    rcases ha with rfl | rfl
    · exact le_rfl
    · exact (pre_lt_post _).le
  have p₂ : pre (X.physical r') ≤ c := by
    rcases hc with rfl | rfl
    · exact le_rfl
    · exact (pre_lt_post _).le
  have hac : a ≤ c := by
    rcases l₂.lt_or_eq with h | h
    · exact ((a₁ _).2 (.inl h)).trans p₂
    · have : X.physical f' ∈ m := not_not.1 fun k => h0 ⟨h, k⟩
      exact ((a₁ _).2 (.inr ⟨h, this⟩)).trans p₂
  have hcR : c ≤ pre (X.physical r) := by
    rcases hc with e | e
    · rw [e]; exact pre_le_pre.2 l₁
    · rcases (b₂ _).1 e.ge with k | k
      · exact absurd k (lt_irrefl _)
      · rw [e]; exact post_le_pre.2 (not_not.1 k.2).2
  have hFa : pre (X.physical f) ≤ a := (pre_le_pre.2 l₃).trans p₁
  have oa : p.On none a := ⟨by rcases ha with rfl | rfl; exacts [pre_layer _, post_layer _],
    hp.2.1.trans_le hFa, (hac.trans hcR).trans_eq hp.2.2.symm⟩
  have oc : p.On none c := ⟨by rcases hc with rfl | rfl; exacts [pre_layer _, post_layer _],
    hp.2.1.trans_le (hFa.trans hac), hcR.trans_eq hp.2.2.symm⟩
  obtain ⟨s₁, s₂, -, ew⟩ := pieces hn hp oa oc hac ha hc
  have m₁ : Same (X.N ω) (span (pre (X.physical f)) a) ((w ∩ Ici (X.physical f')) \ m) := by
    intro t i ht
    have n₁ : t ≠ X.physical r := fun e => hR i (e ▸ ht)
    have n₂ : t ≠ X.physical f := fun e => hF i (e ▸ ht)
    rw [span, mem_ofPred_eq, pre_le_pre, a₂]
    constructor
    · rintro ⟨g₁, g₂⟩
      have g₃ : X.physical f' ≤ t := g₂.elim le_of_lt fun g => g.1.ge
      refine ⟨⟨hw.1 ⟨((l₁.trans l₂).trans g₃).lt_of_ne n₁.symm, g₁.lt_of_ne n₂⟩, g₃⟩, fun g => ?_⟩
      rcases g₂ with g₂ | ⟨rfl, g₂⟩
      · exact g₂.not_ge (hm.2 g).2
      · exact g₂ g
    · rintro ⟨⟨g₁, g₂⟩, g₃⟩
      refine ⟨(hw.2 g₁).2, (mem_Ici.1 g₂).lt_or_eq.imp_right fun g => ⟨g.symm, ?_⟩⟩
      rwa [g]
  have m₂ : Same (X.N ω) (span a c) m := by
    intro t i ht
    have n₁ : t ≠ X.physical r := fun e => hR i (e ▸ ht)
    rw [span, mem_ofPred_eq, a₁, b₂, not_not]
    constructor
    · rintro ⟨g₁ | ⟨rfl, g₁⟩, g₂⟩
      · rcases g₂ with g₂ | ⟨rfl, g₂⟩
        · exact hm.1 ⟨g₂, g₁⟩
        · exact g₂.1
      · exact g₁
    · intro g
      have k := hm.2 g
      constructor
      · rcases k.2.lt_or_eq with q | q
        · exact .inl q
        · exact .inr ⟨q, by rwa [← q]⟩
      · rcases k.1.lt_or_eq with q | q
        · exact .inl q
        · exact .inr ⟨q.symm, by rwa [q], l₁.lt_of_ne fun g' => n₁ (q.symm.trans g'.symm)⟩
  obtain ⟨-, rfl, -⟩ := (s₁.same m₁).first k₁ (ew.symm.trans e)
  have e' : (p.restrict a c).word ++ (p.restrict c (pre (X.physical r))).word = c₂ ++ c₃ := by
    have := (s₁.same m₁).first k₁ (ew.symm.trans e)
    rw [ew, this.1] at e
    exact List.append_cancel_left e
  obtain ⟨-, -, rfl⟩ := (s₂.same m₂).first k₂ e'
  rw [← cost_cut hr' hf' (time_of ha) (time_of hc)]
  have := hk a c oa oc hac
  rwa [le_div_iff₀' hd] at this

/-- The paths of one copy give a path of the film. -/
theorem film_of_joined (hn : regular (X.N ω)) (hr : 0 ≤ r) (hrf : r ≤ f)
    (h : ω ∈ joinedIn X r f U W J K) :
    JoinedIn (launchSpeed X) (-(X.physical f : ℝ)) ((f - r) / X.α) (K / X.d) U W J
      (axis (X.N ω) (X.B ω) u) := by
  have hd : 0 < X.d := Real.sqrt_pos.2 X.pos
  have hRF : X.physical r ≤ X.physical f := physical_le hrf
  obtain ⟨x, hU, y, hW, cs, q, ⟨z, q₁, q₂, c₁, c₂, g₁, g₂, rfl, rfl⟩, hJ, hK, hk⟩ :=
    h (Ioc (X.physical r) (X.physical f)) ⟨Ioo_subset_Ioc_self, Ioc_subset_Icc_self⟩
  cases g₂ with
  | step hu => exact absurd (hu.1.1.trans_eq hu.2) (lt_irrefl _)
  | stop _ =>
  have e₀ : Ioc (X.physical r) (X.physical f) ∩ Ioi (X.physical r) =
      Ioc (X.physical r) (X.physical f) := inter_eq_left.2 fun t ht => mem_Ioi.2 (mem_Ioc.1 ht).1
  rw [e₀, ← window_pre] at g₁
  obtain ⟨ds, hv, hword, hfin, hrew⟩ := of_route hn u (pre_layer _) (pre_le_pre.2 hRF) g₁
  rw [List.append_nil] at hJ hk
  set p := path (pre (X.physical f)) (X.physical r) x ds
  have hp : p.Across (axis (X.N ω) (X.B ω) u) none (pre (X.physical f)) (pre (X.physical r)) :=
    ⟨hv, rfl, rfl⟩
  refine ⟨p, (window_ends hr hrf).2 hp, hU, hfin ▸ hW, (confined_seen hn hp J).2 ?_,
    div_nonneg hK hd.le, fun a c oa oc hac => ?_⟩
  · rw [hword]; exact hJ
  rcases hac.eq_or_lt with rfl | hlt
  · rw [cost_empty]; exact div_nonneg hK hd.le
  have hFa : pre (X.physical f) ≤ a := oa.2.1
  have hcR : c ≤ pre (X.physical r) := oc.2.2
  have tm : ∀ {c d : Layer}, c ≤ d → time c ≤ time d := fun h => Shells.Repeat.time_mono h
  have t₁ : time c ≤ -(X.physical r : ℝ) := tm hcR
  have t₂ : time a ≤ time c := tm hac
  have t₃ : -(X.physical f : ℝ) ≤ time a := tm hFa
  have t₄ : 0 ≤ (X.physical r : ℝ) := NNReal.coe_nonneg _
  obtain ⟨F', hF'⟩ : ∃ F' : Time, (F' : ℝ) = -time a := ⟨⟨-time a, by linarith⟩, rfl⟩
  obtain ⟨R', hR'⟩ : ∃ R' : Time, (R' : ℝ) = -time c := ⟨⟨-time c, by linarith⟩, rfl⟩
  have ha := layer_at (s := F') oa.1 (by rw [hF', neg_neg])
  have hc := layer_at (s := R') oc.1 (by rw [hR', neg_neg])
  have a₁ : pre F' ≤ a ∧ a ≤ post F' := by
    rcases ha with e | e <;> rw [e]
    exacts [⟨le_rfl, (pre_lt_post _).le⟩, ⟨(pre_lt_post _).le, le_rfl⟩]
  have b₁ : pre R' ≤ c ∧ c ≤ post R' := by
    rcases hc with e | e <;> rw [e]
    exacts [⟨le_rfl, (pre_lt_post _).le⟩, ⟨(pre_lt_post _).le, le_rfl⟩]
  have hα := X.pos
  have eF : X.physical (X.α * F') = F' := physical_back F'
  have eR : X.physical (X.α * R') = R' := physical_back R'
  have i₁ : r ≤ (X.α : ℝ) * R' := by
    have : (X.physical r : ℝ) ≤ R' := by linarith
    rwa [physical_coe hr, div_le_iff₀' hα] at this
  have i₂ : (X.α : ℝ) * R' ≤ X.α * F' := mul_le_mul_of_nonneg_left (by linarith) hα.le
  have i₃ : (X.α : ℝ) * F' ≤ f := by
    have : (F' : ℝ) ≤ X.physical f := by linarith
    rwa [physical_coe (hr.trans hrf), le_div_iff₀' hα] at this
  obtain ⟨s₁, s₂, s₃, ew⟩ := pieces hn hp oa oc hac ha hc
  have m₁ : span (pre (X.physical f)) a =
      (Ioc (X.physical r) (X.physical f) ∩ Ici F') \ span a c := by
    ext t
    constructor
    · rintro ⟨g₁, g₂⟩
      exact ⟨⟨⟨post_le_pre.1 (g₂.trans (hac.trans hcR)), pre_le_pre.1 g₁⟩,
        post_le_post.1 (g₂.trans a₁.2)⟩, fun g => not_both g.1 g₂⟩
    · rintro ⟨⟨g₁, g₂⟩, g₃⟩
      refine ⟨pre_le_pre.2 g₁.2, (pre_or_post oa.1 t).resolve_left fun g₄ => ?_⟩
      have g₅ := (pre_or_post oc.1 t).resolve_right fun g => g₃ ⟨g₄, g⟩
      exact ((a₁.1.trans_lt hlt).trans_le (g₅.trans (pre_le_pre.2 g₂))).false
  have m₂ : span c (pre (X.physical r)) =
      (Ioc (X.physical r) (X.physical f) ∩ Iic R') \ span a c := by
    ext t
    constructor
    · rintro ⟨g₁, g₂⟩
      exact ⟨⟨⟨post_le_pre.1 g₂, pre_le_pre.1 ((hFa.trans hac).trans g₁)⟩,
        pre_le_pre.1 (b₁.1.trans g₁)⟩, fun g => not_both g₁ g.2⟩
    · rintro ⟨⟨g₁, g₂⟩, g₃⟩
      refine ⟨(pre_or_post oc.1 t).resolve_right fun g₄ => ?_, post_le_pre.2 g₁.1⟩
      have g₅ := (pre_or_post oa.1 t).resolve_left fun g => g₃ ⟨g, g₄⟩
      exact ((g₅.trans_lt hlt).trans_le (b₁.2.trans (post_le_post.2 g₂))).false
  have hb : Between X (X.α * R') (X.α * F') (span a c) := by
    rw [Between, eF, eR]
    exact ⟨fun t ht => ⟨a₁.2.trans (post_le_pre.2 ht.2), (post_le_pre.2 ht.1).trans b₁.1⟩,
      fun t ht => ⟨post_le_post.1 (ht.2.trans b₁.2), pre_le_pre.1 (a₁.1.trans ht.1)⟩⟩
  have hsub : span a c ⊆ Ioc (X.physical r) (X.physical f) := fun t ht =>
    ⟨post_le_pre.1 (ht.2.trans hcR), pre_le_pre.1 (hFa.trans ht.1)⟩
  have key := hk _ _ (span a c) i₁ i₂ i₃ hb hsub (p.site a) (p.site c) _ _ _ _ _ _
    (hword.symm.trans ew)
    (by change Steps _ _ (X.physical (X.α * F')) _ _ _ _ _; rw [eF, ← m₁]; exact s₁)
    (by change Steps _ _ (X.physical (X.α * R')) _ _ _ _ _; rw [eR]; exact s₂)
    (by change Steps _ _ (X.physical r) _ _ _ _ _
        rw [eR, ← m₂, show y = p.finish from hfin.symm]; exact s₃)
  rw [le_div_iff₀' hd, cost_cut (X := X) (r' := X.α * R') (f' := X.α * F')
    (mul_nonneg hα.le R'.2) (mul_nonneg hα.le F'.2) (by rw [eF, hF', neg_neg])
    (by rw [eR, hR', neg_neg])]
  exact key

variable (X)

/-- **The bridge.** Almost surely the event of one copy is the event of the film. -/
theorem joined_film {e s : ℝ} (he : 0 ≤ e) (hs : 0 ≤ s) (K : ℝ) (U W J : Set ℤ) :
    ∀ᵐ w ∂X.law.prod X.law, JoinedIn (launchSpeed X) (-(X.physical (e + s) : ℝ)) (s / X.α)
        (K / X.d) U W J (Prod.map (Cell.stored X.N X.B) (Cell.stored X.N X.B) w) ↔
      w.2 ∈ joinedIn X e (e + s) U W J K := by
  have h : ∀ᵐ ω ∂X.law, regular (X.N ω) ∧ (∀ i, ¬ ring (X.N ω) i (X.physical e)) ∧
      ∀ i, ¬ ring (X.N ω) i (X.physical (e + s)) := by
    filter_upwards [regular_all X, quiet_all X (X.physical e), quiet_all X (X.physical (e + s))]
      with ω h₁ h₂ h₃ using ⟨h₁, h₂, h₃⟩
  filter_upwards [Measure.quasiMeasurePreserving_snd (μ := X.law) |>.ae h] with w ⟨h₁, h₂, h₃⟩
  have hle : e ≤ e + s := by linarith
  have e₁ : s / (X.α : ℝ) = (e + s - e) / X.α := by rw [add_sub_cancel_left]
  rw [e₁]
  exact ⟨joined_of_film h₁ h₂ h₃ he hle, film_of_joined h₁ he hle⟩

/-- The complements have the same probability. -/
theorem joined_real {e s : ℝ} (he : 0 ≤ e) (hs : 0 ≤ s) (K : ℝ) (U W J : Set ℤ) :
    (X.law.prod X.law).real {w | ¬ JoinedIn (launchSpeed X) (-(X.physical (e + s) : ℝ)) (s / X.α)
        (K / X.d) U W J (Prod.map (Cell.stored X.N X.B) (Cell.stored X.N X.B) w)} =
      X.law.real (joinedIn X e (e + s) U W J K)ᶜ := by
  have h₁ : (X.law.prod X.law).real (univ ×ˢ (joinedIn X e (e + s) U W J K)ᶜ) =
      X.law.real (joinedIn X e (e + s) U W J K)ᶜ := by
    rw [measureReal_def, Measure.prod_prod, measure_univ, one_mul, measureReal_def]
  rw [← h₁]
  refine measureReal_congr ?_
  filter_upwards [joined_film X he hs K U W J] with w hw
  refine (not_congr hw).trans ?_
  exact ⟨fun h => ⟨mem_univ _, h⟩, fun h => h.2⟩

lemma joined_univ {v a s r : ℝ} {A B : Set ℤ} {Y : Cell.AxisZ} :
    Joined v a s r A B Y ↔ JoinedIn v a s r A B univ Y :=
  exists_congr fun _ => and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
    ⟨fun h => ⟨fun _ _ => mem_univ _, h⟩, fun h => h.2⟩

/-- The conclusion of `power_limit` on the film is the bound of L:mix-repeat for one copy. -/
theorem power_copy {e s : ℝ} (he : 0 ≤ e) (hs : 0 ≤ s) {K K' ε : ℝ} {k : ℕ} {U W J : Set ℤ}
    (h : (X.law.prod X.law).real {w | ¬ Joined (launchSpeed X) (-(X.physical (e + s) : ℝ))
        (s / X.α) (K' / X.d) U W (Prod.map (Cell.stored X.N X.B) (Cell.stored X.N X.B) w)} ≤
      (X.law.prod X.law).real {w | ¬ JoinedIn (launchSpeed X) (-(X.physical (e + s) : ℝ))
        (s / X.α) (K / X.d) U W J (Prod.map (Cell.stored X.N X.B) (Cell.stored X.N X.B) w)} ^ k
        + ε) :
    X.law.real (joinedIn X e (e + s) U W univ K')ᶜ ≤
      X.law.real (joinedIn X e (e + s) U W J K)ᶜ ^ k + ε := by
  simp only [joined_univ] at h
  rwa [joined_real X he hs, joined_real X he hs] at h

end OneDiagram

end TetrominoDeposition.Mix.Repeated
