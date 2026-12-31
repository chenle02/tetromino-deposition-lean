/-
Le Chen. Proof of `SlabStep`, the deterministic step of the change after
the cut. Book, Chapter 19, proof of L:mix-a19, "Recognizing the last contact".
-/
module

public import TetrominoDeposition.Mix.SlabPiece

@[expose] public section
noncomputable section

open Function Set
open scoped NNReal

namespace TetrominoDeposition.Mix

open Graphical (Counts Time good ring)

variable {d : ℝ} {n n' : Counts} {w w' : Noise} {a b r t u T : Time} {x x₀ i : ℤ} {m : ℕ}
  {ρ W h C g κ G H p : ℝ}

/-- The best reward down to a site is ⊥ or attained. -/
lemma best_spec (hn : good n) (d : ℝ) (w : Noise) (r t : Time) (x i : ℤ) :
    (pathBest d n w r t x i = ⊥ ∧ ∀ c q, ¬ NoiseRoute d n w r true t x c i q) ∨
      ∃ (c : List ℤ) (q : ℝ), NoiseRoute d n w r true t x c i q ∧
        pathBest d n w r t x i = (q : WithBot ℝ) ∧
        ∀ c' q', NoiseRoute d n w r true t x c' i q' → q' ≤ q := by
  obtain ⟨y,hy⟩ := value_exists hn d w (fun _ => 0) true r t x
  have fin : (pathRewards d n w r t x i).Finite :=
    (hy.greatest.1.image fun c => c.2.2).subset fun q ⟨c,hc⟩ => ⟨(c,i,q),hc,rfl⟩
  unfold pathBest
  by_cases hne : (pathRewards d n w r t x i).Nonempty
  · right
    obtain ⟨c,hc⟩ := hne.csSup_mem fin
    exact ⟨c,_,hc,ite_eq_left hne,fun c' q' k => le_csSup fin.bddAbove ⟨c',k⟩⟩
  · exact Or.inl ⟨ite_eq_right hne,fun c q k => hne ⟨q,c,k⟩⟩

lemma best_ge (hn : good n) {c : List ℤ} {q : ℝ} (k : NoiseRoute d n w r true t x c i q) :
    (q : WithBot ℝ) ≤ pathBest d n w r t x i := by
  rcases best_spec hn d w r t x i with ⟨-,no⟩ | ⟨-,q',-,e,hm⟩
  · exact (no _ _ k).elim
  · rw [e]; exact WithBot.coe_le_coe.2 (hm _ _ k)

/-- Finitely many sites are reached. -/
lemma reach_finite (hn : good n) (d : ℝ) (w : Noise) (r t : Time) (x : ℤ) :
    {i | pathBest d n w r t x i ≠ ⊥}.Finite := by
  obtain ⟨y,hy⟩ := value_exists hn d w (fun _ => 0) true r t x
  refine (hy.greatest.1.image fun c => c.2.1).subset fun i hi => ?_
  rcases best_spec hn d w r t x i with ⟨e,-⟩ | ⟨c,q,k,-⟩
  · exact (hi e).elim
  · exact ⟨(c,i,q),k,rfl⟩

/-- The last site with the colour of the source 0 has it, and the next one does not. -/
lemma cut_spec (hn : good n) (d : ℝ) (w : Noise) (T r : Time) (m : ℕ) (p : ℝ) :
    pathLeft d n w T r m p (pathCut d n w T r m p) ∧
      ¬ pathLeft d n w T r m p (pathCut d n w T r m p + 1) := by
  have f0 := reach_finite hn d w r T 0
  have f1 := reach_finite hn d w r T m
  have ne : {i | pathLeft d n w T r m p i}.Nonempty := by
    obtain ⟨l,hl⟩ := (f0.union f1).bddBelow
    refine ⟨min (l-1) 0,Or.inr ⟨min_le_right _ _,?_,?_⟩⟩
    · by_contra k
      have := hl (Or.inl k)
      omega
    · by_contra k
      have := hl (Or.inr k)
      omega
  have bd : BddAbove {i | pathLeft d n w T r m p i} := by
    obtain ⟨l,hl⟩ := f0.bddAbove
    refine ⟨max l 0,fun i hi => ?_⟩
    rcases hi with ⟨v,hv,-⟩ | ⟨h0,-⟩
    · exact (hl (show pathBest d n w r T 0 i ≠ ⊥ by rw [hv]; exact WithBot.coe_ne_bot)).trans
        (le_max_left _ _)
    · exact h0.trans (le_max_right _ _)
  refine ⟨Int.csSup_mem ne bd,fun k => ?_⟩
  have := le_csSup bd k
  unfold pathCut at this
  omega

/-- Through each reached site the best total is at least the prefix and the continuation. -/
lemma joint_le (hn : good n) (hr : r ≤ T) {v : ℝ}
    (hv : pathJoint d n w T r m p i = (v : WithBot ℝ)) :
    v + pathRest d n w r i ≤ pathTop d n w T m p := by
  have side : ∀ (x : ℤ) (q : ℝ), pathBest d n w r T x i = (q : WithBot ℝ) →
      q + pathRest d n w r i ≤ pathRest d n w T x := by
    intro x q hq
    rcases best_spec hn d w r T x i with ⟨e,-⟩ | ⟨c,q',k,e,-⟩
    · rw [e] at hq; exact (WithBot.bot_ne_coe hq).elim
    · rw [e] at hq
      rw [← WithBot.coe_injective hq, closed_rest, closed_rest]
      exact layer_ge hn k hr
  unfold pathJoint at hv
  unfold pathTop
  rcases max_choice (pathBest d n w r T 0 i) (pathBest d n w r T m i + (p : WithBot ℝ)) with e | e
  · exact (side 0 v (e ▸ hv)).trans (le_max_left _ _)
  · rw [e] at hv
    refine le_trans ?_ (le_max_right _ _)
    rcases best_spec hn d w r T m i with ⟨e',-⟩ | ⟨c,q,-,e',-⟩
    · rw [e', WithBot.bot_add] at hv; exact (WithBot.bot_ne_coe hv).elim
    · rw [e', ← WithBot.coe_add] at hv
      have := WithBot.coe_injective hv
      have := side m q e'
      linarith

lemma near_value {V : WithBot ℝ} {D q : ℝ} (hD : (D : WithBot ℝ) ≤ V + (q : WithBot ℝ)) :
    ∃ v : ℝ, V = v ∧ D ≤ v + q := by
  cases V with
  | bot => exact absurd hD (by rw [WithBot.bot_add]; exact not_le.mpr (WithBot.bot_lt_coe _))
  | coe v => exact ⟨v,rfl,by rw [← WithBot.coe_add] at hD; exact WithBot.coe_le_coe.1 hD⟩

/-- Contact at the level D gives two paths of opposite colours with this level. The path of the
source 0 is best at its site, and it beats the other source there. At the next site the other source
is strictly better. -/
lemma two_colours (hn : good n) {D q : ℝ} (hq : pathTop d n w T m p - q = D)
    (hc : PathContact d n w T r m p q) : ∃ (k : ℤ) (c c' : List ℤ) (v v' : ℝ),
      NoiseRoute d n w r true T 0 c k v ∧ NoiseRoute d n w r true T m c' (k+1) v' ∧
      D ≤ v + pathRest d n w r k ∧ D ≤ v' + p + pathRest d n w r (k+1) ∧
      (∀ c q, NoiseRoute d n w r true T m c k q → q + p ≤ v) ∧
      ∀ c q, NoiseRoute d n w r true T 0 c (k+1) q → q < v' + p := by
  obtain ⟨hl,hr⟩ := cut_spec hn d w T r m p
  obtain ⟨h₁,h₂⟩ := hc
  set k := pathCut d n w T r m p
  change ((pathTop d n w T m p - q : ℝ) : WithBot ℝ) ≤ _ at h₁ h₂
  rw [hq] at h₁ h₂
  obtain ⟨j,ej,hj⟩ := near_value h₁
  obtain ⟨j',ej',hj'⟩ := near_value h₂
  unfold pathJoint at ej ej'
  -- the site k
  obtain ⟨v,ev,lv⟩ : ∃ v : ℝ, pathBest d n w r T 0 k = v ∧
      pathBest d n w r T m k + (p : WithBot ℝ) ≤ v := by
    rcases hl with hl | ⟨-,b₀,b₁⟩
    · exact hl
    · rw [b₀, b₁, WithBot.bot_add, max_self] at ej
      exact (WithBot.bot_ne_coe ej).elim
  rw [ev, max_eq_left lv] at ej
  have ejv := WithBot.coe_injective ej
  -- the site k + 1
  have lt : pathBest d n w r T 0 (k+1) < pathBest d n w r T m (k+1) + (p : WithBot ℝ) := by
    by_contra hge
    have hge := not_lt.1 hge
    rw [max_eq_left hge] at ej'
    exact hr (Or.inl ⟨j',ej',ej' ▸ hge⟩)
  rw [max_eq_right lt.le] at ej'
  rcases best_spec hn d w r T 0 k with ⟨e,-⟩ | ⟨c,v₁,kc,e,-⟩
  · rw [e] at ev; exact (WithBot.bot_ne_coe ev).elim
  rcases best_spec hn d w r T m (k+1) with ⟨e',-⟩ | ⟨c',v',kc',e',-⟩
  · rw [e', WithBot.bot_add] at ej'; exact (WithBot.bot_ne_coe ej').elim
  have e₁ : v₁ = v := WithBot.coe_injective (e.symm.trans ev)
  subst e₁
  rw [e', ← WithBot.coe_add] at ej' lt
  have e₂ := WithBot.coe_injective ej'
  refine ⟨k,c,c',v₁,v',kc,kc',by linarith,by linarith,fun c q hq => ?_,fun c q hq => ?_⟩
  · have h := (add_le_add_left (best_ge hn hq) (p : WithBot ℝ)).trans lv
    rw [← WithBot.coe_add] at h
    exact WithBot.coe_le_coe.1 h
  · exact WithBot.coe_lt_coe.1 ((best_ge hn hq).trans_lt lt)

/-- Two winning paths of opposite colours have no common point. -/
lemma no_common {k : ℤ} {c c' : List ℤ} {v v' : ℝ}
    (h₁ : ∀ c q, NoiseRoute d n w r true T m c k q → q + p ≤ v)
    (h₂ : ∀ c q, NoiseRoute d n w r true T 0 c (k+1) q → q < v' + p) {s : Time} {z : ℤ}
    (hv : Visits d n w r true T 0 c k v s z) (hv' : Visits d n w r true T m c' (k+1) v' s z) :
    False := by
  obtain ⟨a₁,a₂,q₁,q₂,-,rfl,hs,hsT,k₁,k₂⟩ := hv
  obtain ⟨b₁,b₂,q₁',q₂',-,rfl,-,-,k₁',k₂'⟩ := hv'
  have := h₁ _ _ (k₁'.append hsT hs.le k₂)
  have := h₂ _ _ (k₁.append hsT hs.le k₂')
  linarith

/-- The best total rises by at most the level of the exclusion for one path and the loss. -/
lemma SlabPair.top_le (P : SlabPair d n n' w w' a b x₀ ρ W h C g κ) (hH : 0 ≤ H) (hab : a ≤ b)
    (hbT : b ≤ T) (one : ∀ s e t x c y q, ¬ HighPiece d n' w' a b x₀ W g H s e t x c y q)
    (m : ℕ) (p : ℝ) : pathTop d n' w' T m p ≤ pathTop d n w T m p + H + slabLoss W h C g κ := by
  have side : ∀ x : ℤ, pathRest d n' w' T x ≤ pathRest d n w T x + H + slabLoss W h C g κ := by
    intro x
    rw [closed_rest, closed_rest]
    obtain ⟨c,i,k⟩ := (layer_spec P.new d w' true T x).1
    rcases P.whole hH (zero_le (a := a)) hab hbT k with low | ⟨s,e,t,x',c',y,q,hp,-⟩
    · rwa [layer_zero P.old, add_zero] at low
    · exact (one _ _ _ _ _ _ _ hp).elim
  unfold pathTop
  refine max_le ?_ ?_
  · linarith [side 0, le_max_left (pathRest d n w T 0) (p + pathRest d n w T m)]
  · linarith [side m, le_max_right (pathRest d n w T 0) (p + pathRest d n w T m)]

/-- Below the slab no contact reaches the level of the exclusion for two paths and the loss. -/
lemma SlabPair.no_contact (P : SlabPair d n n' w w' a b x₀ ρ W h C g κ) (hG : 0 ≤ G) (hab : a ≤ b)
    (hbT : b ≤ T) (hu : u ≤ a) {D : ℝ}
    (hD : pathTop d n w T m p + G + slabLoss W h C g κ < D)
    (two : ∀ s e t x c y q s' e' t' x' c' y' q', HighPiece d n' w' a b x₀ W g G s e t x c y q →
      HighPiece d n' w' a b x₀ W g G s' e' t' x' c' y' q' →
        ∃ v z, Visits d n' w' s e t x c y q v z ∧ Visits d n' w' s' e' t' x' c' y' q' v z) :
    ¬ PathContact d n' w' T u m p (pathTop d n' w' T m p - D) := by
  intro hc
  obtain ⟨k,c,c',v,v',k₁,k₂,l₁,l₂,b₁,b₂⟩ := two_colours P.new (sub_sub_cancel _ _) hc
  rw [closed_rest, P.rest_low hu] at l₁ l₂
  have t₀ := le_max_left (pathRest d n w T 0) (p + pathRest d n w T m)
  have t₁ := le_max_right (pathRest d n w T 0) (p + pathRest d n w T m)
  change _ ≤ pathTop d n w T m p at t₀ t₁
  rw [closed_rest] at t₀ t₁
  rcases P.whole hG hu hab hbT k₁ with low | ⟨_,_,_,_,_,_,_,hp,hv⟩
  · linarith
  rcases P.whole hG hu hab hbT k₂ with low | ⟨_,_,_,_,_,_,_,hp',hv'⟩
  · linarith
  obtain ⟨s,z,g₁,g₂⟩ := two _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hp'
  exact no_common b₁ b₂ (hv s z g₁) (hv' s z g₂)

/-- Above the slab the prefixes and the change of colour are the same. -/
lemma SlabPair.best_high (P : SlabPair d n n' w w' a b x₀ ρ W h C g κ) (hb : b ≤ r) (hr : r ≤ T)
    (x i : ℤ) : pathBest d n' w' r T x i = pathBest d n w r T x i := by
  have e : pathRewards d n' w' r T x i = pathRewards d n w r T x i := by
    ext q
    exact exists_congr fun c => P.route_high (e := true) hb hr
  unfold pathBest
  rw [e]

lemma SlabPair.cut_high (P : SlabPair d n n' w w' a b x₀ ρ W h C g κ) (hb : b ≤ r) (hr : r ≤ T)
    (m : ℕ) (p : ℝ) : pathCut d n' w' T r m p = pathCut d n w T r m p := by
  unfold pathCut pathLeft
  simp only [P.best_high hb hr]

/-- From both sites next to the change of colour the continuation gains β less what is lost on the
way. -/
lemma SlabPair.raise (P : SlabPair d n n' w w' a b x₀ ρ W h C g κ) {r₀ : Time} {k : ℤ}
    {β lam μ : ℝ} (hab : a ≤ b) (hb : b ≤ r₀) (hr : r₀ ≤ r) (hμ : μ ≤ ρ)
    (old : OldPath d n w a b r₀ r x₀ k g lam μ) (new : GoodChange d n' w' a b x₀ W g β H G)
    (hi : i = k ∨ i = k + 1) :
    pathRest d n w r i + (β - lam - 2*μ - h) ≤ pathRest d n' w' r i := by
  obtain ⟨c,q,k₁,e₁⟩ := old.both i hi
  obtain ⟨c₁,c₂,j,q₁,q₂,k₂,-,e₂,hj,e₃⟩ := old.best
  obtain ⟨c₃,q₃,k₃,e₄⟩ := new.back
  have hρ : |(x₀:ℝ) - x₀| ≤ ρ := by
    rw [sub_self, abs_zero]; linarith [P.width, P.room]
  have sp := P.slab.space a ⟨le_rfl,hab⟩ true true j x₀ (hj.trans hμ) hρ
  have k₁' := (P.route_high (e := true) hb hr).2 k₁
  have k₂' := (P.route_high (e := true) le_rfl hb).2 k₂
  have all := layer_ge P.new (((k₁'.append hr hb k₂').append (hb.trans hr) hab k₃))
    (show before true a r from hab.trans (hb.trans hr))
  rw [P.rest_low le_rfl] at all
  simp only [closed_rest] at e₁ e₂ ⊢
  linarith

/-- **The deterministic step on the sticky layer.** -/
theorem slabStep : SlabStep := by
  intro d hd hd1 n n' w w' hn hn' hw hw' a b r₀ r T hab hb hr hrT x₀ ρ W h C g κ β H G lam μ h₀ θ
    hW hρ hμ hh hC hg hκ hθ hβ same slab new m p old hc
  have P : SlabPair d n n' w w' a b x₀ ρ W h C g κ :=
    ⟨hd,hd1,hn,hn',hw,hw',hW,hρ,hh,hC,hg,hκ,same,slab⟩
  have hbr : b ≤ r := hb.trans hr
  have hbT : b ≤ T := hbr.trans hrT
  -- a path of no duration earns nothing, so both levels are positive
  have still : ∀ L : ℝ, L ≤ 0 → HighPiece d n' w' a b x₀ W g L a true a x₀ [] x₀
      (topValue true (w' x₀) a - w' x₀ a) := fun L hL =>
    ⟨le_rfl,hab,le_rfl,by simpa using hW,by simpa using hW,
      .stop fun v hv => absurd (hv.1.trans_le hv.2) (lt_irrefl _),by
        rw [top_closed, sub_self, sub_self, mul_zero, zero_add]; exact hL⟩
  have hH : 0 ≤ H := le_of_lt (not_le.1 fun k => new.one _ _ _ _ _ _ _ (still H k))
  have hG : 0 ≤ G := by
    refine le_of_lt (not_le.1 fun k => ?_)
    obtain ⟨v,z,⟨-,-,-,-,-,-,h₁,h₂,-⟩,-⟩ := new.two _ _ _ _ _ _ _ _ _ _ _ _ _ _
      (still G k) (still G k)
    exact h₁.not_ge h₂
  -- the level M + θ + 1 is reached at both sites
  have level : ∀ i, i = pathCut d n w T r m p ∨ i = pathCut d n w T r m p + 1 →
      pathNear d n w T r m p h₀ i → ∃ v : ℝ, pathJoint d n' w' T r m p i = v ∧
        pathTop d n w T m p + θ + 1 ≤ v + pathRest d n' w' r i := by
    intro i hi hnear
    obtain ⟨v,ev,hv⟩ := near_value hnear
    refine ⟨v,?_,?_⟩
    · rw [← ev]
      unfold pathJoint
      rw [P.best_high hbr hrT, P.best_high hbr hrT]
    · have := P.raise hab hb hr hμ old new hi
      change pathTop d n w T m p - h₀ ≤ _ at hv
      linarith
  obtain ⟨v,ev,hv⟩ := level _ (Or.inl rfl) hc.1
  obtain ⟨v',ev',hv'⟩ := level _ (Or.inr rfl) hc.2
  have reach : ∀ (i : ℤ) (v : ℝ), pathJoint d n' w' T r m p i = v →
      pathTop d n w T m p + θ + 1 ≤ v + pathRest d n' w' r i → pathNear d n' w' T r m p
        (pathTop d n' w' T m p - (pathTop d n w T m p + θ) - 1) i := by
    intro i v ev hv
    change ((pathTop d n' w' T m p - _ : ℝ) : WithBot ℝ) ≤ _
    rw [ev, ← WithBot.coe_add]
    exact WithBot.coe_le_coe.2 (by linarith)
  refine ⟨hv.trans (joint_le hn' hrT ev),P.top_le hH hab hbT new.one m p,?_,fun u hu =>
    P.no_contact hG hab hbT hu (by linarith) new.two⟩
  unfold PathContact
  rw [P.cut_high hbr hrT]
  exact ⟨reach _ v ev hv,reach _ v' ev' hv'⟩

/-- The step at a whole allowance j, as the recursion uses it: contact at the cut r, none at any cut
below the slab, and j at most H and the loss less θ. -/
theorem last_whole {M M' θ L : ℝ} {n : Counts} {w : Noise} {T r a : Time} (h₁ : M + θ + 1 ≤ M')
    (h₂ : M' ≤ M + L) (h₃ : PathContact d n w T r m p (M' - (M + θ) - 1))
    (h₄ : ∀ u ≤ a, ¬ PathContact d n w T u m p (M' - (M + θ))) :
    ∃ j : ℕ, (j:ℝ) ≤ L - θ ∧ PathContact d n w T r m p j ∧
      ∀ u ≤ a, ¬ PathContact d n w T u m p j := by
  have mono : ∀ {u : Time} {q q' : ℝ}, q ≤ q' → PathContact d n w T u m p q →
      PathContact d n w T u m p q' := fun hq hc =>
    have le := WithBot.coe_le_coe.2 (sub_le_sub_left hq (pathTop d n w T m p))
    ⟨le.trans hc.1,le.trans hc.2⟩
  have low := Nat.floor_le (show 0 ≤ M' - (M + θ) by linarith)
  have up := (Nat.lt_floor_add_one (M' - (M + θ))).le
  exact ⟨⌊M' - (M + θ)⌋₊,by linarith,mono (by linarith) h₃,fun u hu hc => h₄ u hu (mono low hc)⟩

end TetrominoDeposition.Mix
