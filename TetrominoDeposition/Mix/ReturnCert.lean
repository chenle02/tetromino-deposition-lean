/-
Le Chen. Proof of `UniformReturnSupply`, third part: from paths of the
sticky layer to the certificates of `PowerDisjointUnion`. A path uses a finite set of
launches, S marks at its stays included, and visits the site of each at its time. Two paths
without a common point therefore use disjoint sets. The cuts are moved out to a countable
dense set of ages. Book, Chapter 19, L:mix-n-f08, "Disjoint occurrence".
-/
module

public import TetrominoDeposition.Mix.ReturnTarget
public import TetrominoDeposition.Mix.SlabRoutes
public import TetrominoDeposition.Mix.Bridge
public import TetrominoDeposition.Cell.PowerDisjointConsumerClosure
public import TetrominoDeposition.Cell.PowerDisjointUnionClosure

@[expose] public section
noncomputable section

open Function MeasureTheory Set
open scoped NNReal ENNReal

namespace TetrominoDeposition.Mix

open Graphical Cell Cell.DisjCert Bridge
open Ages (Diagram)

/-! ### The launches of a path -/

section Keys

variable {n : Counts} {b : Bits} {w : Noise} {r d κ : ℝ} {a t u v : Time} {e : Bool} {x y z : ℤ}
  {c : List ℤ} {q : ℝ}

/-- A visit is kept when the path is prolonged upwards at its site. -/
lemma Visits.lift {E : Counts} (hu : u ∈ window e a t)
    (hq : ∀ v ∈ window e a t, ring E y v → v < u) (h : Visits r E w a false u y c x q v z) :
    Visits r E w a e t y c x (topValue e (w y) t - leftLim (w y) u + q) v z := by
  obtain ⟨c₁,c₂,q₁,q₂,rfl,rfl,h₁,h₂,h₃,h₄⟩ := h
  have hvu : v < u := h₂
  exact ⟨c₁,c₂,_,q₂,rfl,(add_assoc _ _ _).symm,h₁,before_lt (hvu.trans_le (window_bounds hu).2),
    Bridge.lift (window_raise hu hvu) (fun s hs => hq s (window_lower h₁.le hs)) h₃,h₄⟩

/-- A path visits its first site at the last mark there. -/
lemma visits_top {E : Counts} (h : NoiseRoute r E w a e t y c x q) (hu : u ∈ window e a t)
    (last : ∀ v ∈ window e a t, ring E y v → v ≤ u) : Visits r E w a e t y c x q u y := by
  have hau := (window_bounds hu).1
  have k := h.rest_cut (window_before hu) hau.le fun v hv hr =>
    (window_bounds hv).1.not_ge (last v (window_lower hau.le hv) hr)
  exact ⟨[],c,_,_,rfl,(add_sub_cancel _ _).symm,hau,window_before hu,k⟩

/-- The launch k is met by the path: the path is at its site at its time. -/
def Met (d κ : ℝ) (n : Counts) (b : Bits) (a : Time) (e : Bool) (t : Time) (y : ℤ) (c : List ℤ)
    (x : ℤ) (q : ℝ) (k : Key) : Prop :=
  ∃ u, ring n k.1 u ∧ k.2 = leftLim (n k.1) u ∧
    Visits d (stream true n b) (plain d κ n b) a e t y c x q u k.1

/-- As `Bridge.to_route_aux`, with the launches. -/
lemma to_keys_aux (k l : ℕ) {t : Time} {e : Bool} {x y : ℤ} {c : List ℤ} {q : ℝ} (hn : regular n)
    (hk : c.length = k) (hl : seen e (n y) t = l) (hat : a ≤ t) (he : e = false → a < t)
    (h : NoiseRoute d (stream true n b) (plain d κ n b) a e t y c x q) :
    ∃ l z S, UsedKeys n (marks b) a S y (window e a t) l x z ∧ q = d * z - κ * ((t:ℝ) - a) ∧
      ∀ k ∈ S, Met d κ n b a e t y c x q k := by
  classical
  rcases last_or_none hn (marks b) y (w := window e a t) (t := t)
    (fun v hv => (mem_window.mp hv).2.1) with no | ⟨u,i,g,L⟩
  · have no' v hv hr := no v hv (cover_iff.mpr hr)
    cases h with
    | stop _ =>
      refine ⟨[],0,∅,.stop no,?_,by simp⟩
      rw [top_empty hn hat he no']
      push_cast
      ring
    | step hu hit => exact absurd ((stream_iff hn true).mp hit).1 (no' _ hu)
  · obtain ⟨hu,⟨hr,rfl⟩,hit,last⟩ := L
    obtain rfl : y = i := by
      have := hit
      rw [marks, (cell_data _).1, Finset.mem_singleton] at this
      exact sub_eq_zero.mp this
    have last' v hv hr := last v hv (cover_iff.mpr hr)
    have head := visits_top h hu fun v hv k => last' v hv ((stream_iff hn _).mp k).1
    obtain ⟨h1,h2,h3⟩ := mem_window.mp hu
    cases hb : b (y,leftLim (n y) u) with
    | true =>
      have hr' := (stream_iff hn true).mpr ⟨hr,hb⟩
      cases h with
      | stop no => exact absurd hr' (no u hu)
      | @step _ _ _ v c rest _ q hv hit' lastv hc tail =>
        obtain rfl : u = v := (lastv u hu hr').antisymm (last' v hv ((stream_iff hn _).mp hit').1)
        obtain ⟨l,z,S,hl,hz,hS⟩ := to_keys_aux rest.length _ hn rfl rfl h1.le (fun _ => h1) tail
        have hread : c ∈ readers (marks b (y,leftLim (n y) u)) := by
          rw [marks, (cell_data _).2.1, hb]
          simpa using hc
        refine ⟨c :: l,_,_,.step hu ⟨hr,rfl⟩ hit last hread (by simpa [window] using hl),?_,?_⟩
        · have hw := (cell_data (b (y,leftLim (n y) u))).2.2 c hread
          rw [sub_self, show marks b (y,leftLim (n y) u) = cell (b (y,leftLim (n y) u)) from rfl,
            hw, top_after hn hu last', hz]
          split_ifs <;> push_cast <;> ring
        · intro k hk
          rcases Finset.mem_insert.mp hk with rfl | hk
          · exact ⟨u,hr,rfl,head⟩
          · obtain ⟨v,k₁,k₂,k₃⟩ := hS k hk
            exact ⟨v,k₁,k₂,k₃.step hu hit' lastv hc⟩
    | false =>
      have hq v (hv : v ∈ window e a t) (hr' : ring (stream true n b) y v) : v < u := by
        obtain ⟨k1,k2⟩ := (stream_iff hn true).mp hr'
        refine lt_of_le_of_ne (last' v hv k1) ?_
        rintro rfl
        exact absurd (hb.symm.trans k2) (by simp)
      have hlt := left_le_seen hn hu hr
      obtain ⟨l,z,S,hl,hz,hS⟩ := to_keys_aux k _ hn hk rfl h1.le (fun _ => h1) (lower hu hq h)
      have hread : 0 ∈ readers (marks b (y,leftLim (n y) u)) := by
        rw [marks, (cell_data _).2.1, hb]
        simp
      refine ⟨0 :: l,_,_,.step hu ⟨hr,rfl⟩ hit last hread (by simpa [window] using hl),?_,?_⟩
      · have hw := (cell_data (b (y,leftLim (n y) u))).2.2 0 hread
        have hp := plain_ring (d := d) (κ := κ) hn ((stream_iff hn false).mpr ⟨hr,hb⟩)
        rw [top_after hn hu last'] at hz
        rw [sub_self, show marks b (y,leftLim (n y) u) = cell (b (y,leftLim (n y) u)) from rfl, hw]
        push_cast
        linear_combination hz + hp
      · intro k hk
        rcases Finset.mem_insert.mp hk with rfl | hk
        · exact ⟨u,hr,rfl,head⟩
        · obtain ⟨v,k₁,k₂,k₃⟩ := hS k hk
          have m := k₃.lift hu hq
          rw [add_sub_cancel] at m
          exact ⟨v,k₁,k₂,m⟩
termination_by (k,l)
decreasing_by
  all_goals first
    | exact Prod.Lex.right _ (hl ▸ hlt)
    | exact Prod.Lex.left _ _ (hk ▸ Nat.lt_succ_self _)

/-- **The launches of a path.** Its reward is that of its launches, and it meets each of them. -/
theorem to_keys (hn : regular n) (hs : before e a t)
    (h : NoiseRoute d (stream true n b) (plain d κ n b) a e t y c x q) :
    ∃ l z S, UsedKeys n (marks b) a S y (window e a t) l x z ∧ q = d * z - κ * ((t:ℝ) - a) ∧
      ∀ k ∈ S, Met d κ n b a e t y c x q k :=
  to_keys_aux _ _ hn rfl rfl (before_le hs) (fun he => by subst he; exact hs) h

/-- A launch is known by its site and its index. -/
lemma ring_index (hn : regular n) {i : ℤ} (hu : ring n i u) (hv : ring n i v)
    (h : leftLim (n i) u = leftLim (n i) v) : u = v := by
  have one {u v : Time} (hu : ring n i u) (h : leftLim (n i) u = leftLim (n i) v) : ¬ u < v :=
    fun k => absurd (hu.2.trans_le ((hn i).2.1.le_leftLim k)) (by rw [h]; exact lt_irrefl _)
  exact le_antisymm (not_lt.mp (one hv h.symm)) (not_lt.mp (one hu h))

end Keys

/-! ### The change of clock and the certificates -/

section Clock

variable {S : Type*} [MeasurableSpace S] (X : Diagram S) {ω : S}

lemma visits_clock {E : Counts} {w : Noise} {r : ℝ} (φ : Time ≃o Time) (hE : ∀ i, IsCadlag (E i))
    (hw : ∀ i, IsCadlag (w i)) {a t v : Time} {e : Bool} {x y z : ℤ} {c : List ℤ} {q : ℝ}
    (h : Visits r E w (φ a) e (φ t) x c y q (φ v) z) :
    Visits r (fun i s => E i (φ s)) (fun i s => w i (φ s)) a e t x c y q v z := by
  obtain ⟨c₁,c₂,q₁,q₂,hc,hq,h₁,h₂,h₃,h₄⟩ := h
  refine ⟨c₁,c₂,q₁,q₂,hc,hq,φ.lt_iff_lt.mp h₁,?_,(route_iff φ hE hw).mpr h₃,
    (route_iff φ hE hw).mpr h₄⟩
  cases e
  · exact φ.lt_iff_lt.mp h₂
  · exact φ.le_iff_le.mp h₂

/-- The launches of a path of the sticky layer. The path visits the site of each of them. -/
theorem sticky_keys (hn : good (X.N ω)) {a t : Time} {e : Bool} {x y : ℤ} {c : List ℤ} {q : ℝ}
    (hs : before e a t) (h : NoiseRoute X.d (eClocks X ω) (sNoise X ω) a e t x c y q) :
    ∃ l z K, UsedKeys (X.N ω) (marks (X.B ω)) (clock X a) K x (window e (clock X a) (clock X t))
        l y z ∧ q = X.d * z - X.drift * ((t:ℝ) - a) ∧
      ∀ k ∈ K, ∃ v, ring (X.N ω) k.1 (clock X v) ∧ k.2 = leftLim (X.N ω k.1) (clock X v) ∧
        Visits X.d (eClocks X ω) (sNoise X ω) a e t x c y q v k.1 := by
  have hE i := (((decomposition _ hn.1 (X.B ω)).2 true).1 i).2.2.1
  have hW := plain_cadlag hn.1 (X.B ω) X.d (slip X)
  rw [eClocks_eq, sNoise_eq] at h ⊢
  have hs' : before e (clock X a) (clock X t) := by
    cases e
    · exact (clock X).lt_iff_lt.mpr hs
    · exact (clock X).le_iff_le.mpr hs
  obtain ⟨l,z,K,hK,hq,m⟩ := to_keys hn.1 hs' ((route_iff (clock X) hE hW).mp h)
  refine ⟨l,z,K,hK,?_,fun k hk => ?_⟩
  · rw [hq, mul_sub, mul_sub, slip_clock, slip_clock]
  · obtain ⟨u,h₁,h₂,h₃⟩ := m k hk
    obtain ⟨v,rfl⟩ := (clock X).surjective u
    exact ⟨v,h₁,h₂,visits_clock (clock X) hE hW h₃⟩

/-- The window tests of the slab [s,b] for paths that start within W of x₀ and earn G more than the
speed g. The cuts are s, b or in Q. -/
def wins (Q : Set Time) (s b : Time) (x₀ : ℤ) (W g G : ℝ) : Set WinSpec :=
  {w | ∃ (u v : Time) (h : u ≤ v) (y z : ℤ), u ∈ insert s Q ∧ v ∈ insert b Q ∧ s ≤ u ∧ v ≤ b ∧
    |(y:ℝ) - x₀| ≤ W ∧ g * ((v:ℝ) - u) + G ≤ X.d * z - X.drift * ((v:ℝ) - u) ∧
    w = ⟨initialLine 0,y,clock X u,clock X v,z,(clock X).monotone h⟩}

lemma wins_countable {Q : Set Time} (hQ : Q.Countable) (s b : Time) (x₀ : ℤ) (W g G : ℝ) :
    (wins X Q s b x₀ W g G).Countable := by
  classical
  let f : (ℤ × ℤ) × Time × Time → WinSpec := fun p => if h : p.2.1 ≤ p.2.2 then
    ⟨initialLine 0,p.1.1,clock X p.2.1,clock X p.2.2,p.1.2,(clock X).monotone h⟩
    else ⟨initialLine 0,0,0,0,0,le_rfl⟩
  refine (((to_countable (univ : Set (ℤ × ℤ))).prod
    ((hQ.insert s).prod (hQ.insert b))).image f).mono ?_
  rintro _ ⟨u,v,h,y,z,hu,hv,-,-,-,-,rfl⟩
  exact ⟨((y,z),(u,v)),⟨mem_univ _,hu,hv⟩,dite_eq_left h⟩

/-- Cuts of Q just outside a given piece. -/
lemma outer_cuts {Q : Set Time} (hQ : Dense Q) {s a t b : Time} (hsa : s ≤ a) (htb : t ≤ b)
    {δ : ℝ} (hδ : 0 < δ) : ∃ u ∈ insert s Q, ∃ v ∈ insert b Q, s ≤ u ∧ u ≤ a ∧ t ≤ v ∧ v ≤ b ∧
      (a:ℝ) - u ≤ δ ∧ (v:ℝ) - t ≤ δ := by
  let η : Time := ⟨δ,hδ.le⟩
  have hη : 0 < η := hδ
  have low : ∃ u ∈ insert s Q, s ≤ u ∧ u ≤ a ∧ (a:ℝ) - u ≤ δ := by
    rcases hsa.eq_or_lt with rfl | hsa
    · exact ⟨s,mem_insert _ _,le_rfl,le_rfl,by simpa using hδ.le⟩
    · obtain ⟨u,hu,h₁,h₂⟩ := hQ.exists_between
        (max_lt hsa (tsub_lt_self (bot_le.trans_lt hsa) hη) : max s (a - η) < a)
      refine ⟨u,mem_insert_of_mem _ hu,(le_max_left _ _).trans h₁.le,h₂.le,?_⟩
      have : a ≤ u + η := tsub_le_iff_right.mp ((le_max_right _ _).trans h₁.le)
      have : (a:ℝ) ≤ u + δ := by exact_mod_cast this
      linarith
  have high : ∃ v ∈ insert b Q, t ≤ v ∧ v ≤ b ∧ (v:ℝ) - t ≤ δ := by
    rcases htb.eq_or_lt with rfl | htb
    · exact ⟨t,mem_insert _ _,le_rfl,le_rfl,by simpa using hδ.le⟩
    · obtain ⟨v,hv,h₁,h₂⟩ := hQ.exists_between
        (lt_min htb (lt_add_of_pos_right t hη) : t < min b (t + η))
      refine ⟨v,mem_insert_of_mem _ hv,h₁.le,h₂.le.trans (min_le_left _ _),?_⟩
      have : v ≤ t + η := h₂.le.trans (min_le_right _ _)
      have : (v:ℝ) ≤ t + δ := by exact_mod_cast this
      linarith
  obtain ⟨u,hu,h₁,h₂,h₃⟩ := low
  obtain ⟨v,hv,k₁,k₂,k₃⟩ := high
  exact ⟨u,hu,v,hv,h₁,h₂,k₁,k₂,h₃,k₃⟩

/-- A high piece passes a window test on its own launches: there are a test of `wins` and a set K of
launches that the path meets, such that K is the set of used launches in a window of the test. -/
lemma piece_keys (hn : good (X.N ω)) {Q : Set Time} (hQ : Dense Q) {s b : Time} {x₀ : ℤ}
    {W g G G' : ℝ} (hG : G' < G) {a t : Time} {e : Bool} {x y : ℤ} {c : List ℤ} {q : ℝ}
    (h : HighPiece X.d (eClocks X ω) (sNoise X ω) s b x₀ W g G a e t x c y q) :
    ∃ w ∈ wins X Q s b x₀ W g G', ∃ (z : ℤ) (l : List ℤ) (K : Finset Key), w.h = initialLine 0 ∧
      w.z = z ∧ w.s ≤ clock X a ∧ window e (clock X a) (clock X t) ⊆ Ioc w.s w.t ∧
      UsedKeys (X.N ω) (marks (X.B ω)) (clock X a) K w.y (window e (clock X a) (clock X t)) l y z ∧
      ∀ k ∈ K, ∃ v, ring (X.N ω) k.1 (clock X v) ∧ k.2 = leftLim (X.N ω k.1) (clock X v) ∧
        Visits X.d (eClocks X ω) (sNoise X ω) a e t x c y q v k.1 := by
  obtain ⟨l,z,K,hK,hq,m⟩ := sticky_keys X hn h.order h.route
  have hA : 0 < 2 * (|g + X.drift| + 1) := by positivity
  obtain ⟨u,hu,v,hv,h₁,h₂,h₃,h₄,h₅,h₆⟩ :=
    outer_cuts hQ h.low h.high (div_pos (sub_pos.mpr hG) hA)
  have hat := before_le h.order
  have huv : u ≤ v := h₂.trans (hat.trans h₃)
  refine ⟨⟨initialLine 0,x,clock X u,clock X v,z,(clock X).monotone huv⟩,
    ⟨u,v,huv,x,z,hu,hv,h₁,h₄,h.start,?_,rfl⟩,z,l,K,rfl,rfl,(clock X).monotone h₂,?_,hK,m⟩
  · have hE := h.earns
    rw [hq] at hE
    set δ := (G - G') / (2 * (|g + X.drift| + 1)) with hδ
    have e : δ * (2 * (|g + X.drift| + 1)) = G - G' := div_mul_cancel₀ _ hA.ne'
    have δ0 : 0 < δ := div_pos (sub_pos.mpr hG) hA
    have k : 0 ≤ (a:ℝ) - u + (v - t) := by
      have : (u:ℝ) ≤ a := by exact_mod_cast h₂
      have : (t:ℝ) ≤ v := by exact_mod_cast h₃
      linarith
    have k₁ : (g + X.drift) * ((a:ℝ) - u + (v - t)) ≤ |g + X.drift| * (2 * δ) :=
      (mul_le_mul_of_nonneg_right (le_abs_self _) k).trans
        (mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _))
    nlinarith
  · intro r hr
    have := window_bounds hr
    exact ⟨((clock X).monotone h₂).trans_lt this.1,this.2.trans ((clock X).monotone h₃)⟩

/-- A high piece passes a window test of the full field. -/
theorem piece_wins (hn : good (X.N ω)) {Q : Set Time} (hQ : Dense Q) {s b : Time} {x₀ : ℤ}
    {W g G G' : ℝ} (hG : G' < G) {a t : Time} {e : Bool} {x y : ℤ} {c : List ℤ} {q : ℝ}
    (h : HighPiece X.d (eClocks X ω) (sNoise X ω) s b x₀ W g G a e t x c y q) :
    ∃ w ∈ wins X Q s b x₀ W g G', w.z ≤ WinScore (X.N ω) (X.B ω) w := by
  obtain ⟨⟨f,y',s',t',z',hst⟩,hw,z,l,K,hf,hz,hs,hW,hK,-⟩ := piece_keys X hn hQ hG h
  obtain rfl : f = initialLine 0 := hf
  obtain rfl : z' = z := hz
  exact ⟨_,hw,UGrid.cert_le_score_gen hn (S := K)
    (routeUsedCert _ _ hn s' _ t' hs _ hW _ _ _ _ z K hK le_rfl)⟩

/-- **The bridge.** Two high pieces without a common point give disjoint certificates for two window
tests: the event on the left of `PowerDisjointUnion`. -/
theorem pair_wins (hn : good (X.N ω)) {Q : Set Time} (hQ : Dense Q) {s b : Time} {x₀ : ℤ}
    {W g G G' : ℝ} (hG : G' < G) {a₁ t₁ a₂ t₂ : Time} {e₁ e₂ : Bool} {x₁ y₁ x₂ y₂ : ℤ}
    {c₁ c₂ : List ℤ} {q₁ q₂ : ℝ}
    (h₁ : HighPiece X.d (eClocks X ω) (sNoise X ω) s b x₀ W g G a₁ e₁ t₁ x₁ c₁ y₁ q₁)
    (h₂ : HighPiece X.d (eClocks X ω) (sNoise X ω) s b x₀ W g G a₂ e₂ t₂ x₂ c₂ y₂ q₂)
    (no : ¬ ∃ v z, Visits X.d (eClocks X ω) (sNoise X ω) a₁ e₁ t₁ x₁ c₁ y₁ q₁ v z ∧
      Visits X.d (eClocks X ω) (sNoise X ω) a₂ e₂ t₂ x₂ c₂ y₂ q₂ v z) :
    ∃ S₁ S₂ : Finset Key, Disjoint S₁ S₂ ∧
      (∃ w ∈ wins X Q s b x₀ W g G', WinCert (X.N ω) (X.B ω) w S₁) ∧
      ∃ w ∈ wins X Q s b x₀ W g G', WinCert (X.N ω) (X.B ω) w S₂ := by
  obtain ⟨⟨f,y',s',t',z',hst⟩,hw,z,l,K,hf,hz,hs,hW,hK,m⟩ := piece_keys X hn hQ hG h₁
  obtain ⟨⟨f',y'',s'',t'',z'',hst'⟩,hw',z₂,l',K',hf',hz',hs',hW',hK',m'⟩ :=
    piece_keys X hn hQ hG h₂
  obtain rfl : f = initialLine 0 := hf
  obtain rfl : z' = z := hz
  obtain rfl : f' = initialLine 0 := hf'
  obtain rfl : z'' = z₂ := hz'
  have hd : Disjoint K K' := by
    rw [Finset.disjoint_left]
    intro k hk hk'
    obtain ⟨u,r₁,i₁,v₁⟩ := m k hk
    obtain ⟨v,r₂,i₂,v₂⟩ := m' k hk'
    obtain rfl : u = v := (clock X).injective (ring_index hn.1 r₁ r₂ (i₁.symm.trans i₂))
    exact no ⟨u,k.1,v₁,v₂⟩
  obtain ⟨T₁,T₂,hT,C₁,C₂⟩ := twoRouteDisjointCert _ _ hn s' _ t' s'' _ t'' hs hs' _ _ hW hW'
    _ _ _ _ _ _ _ z _ z₂ K K' hK hK' le_rfl le_rfl hd
  exact ⟨T₁,T₂,hT,⟨_,hw,C₁⟩,_,hw',C₂⟩

end Clock

/-! ### The chances -/

universe v

variable {S : Type v} [MeasurableSpace S] (X : Diagram S)

/-- (E:mix-n-f08-1), one path: a high piece has at most the chance of the window tests. -/
theorem piece_chance {Q : Set Time} (hQ : Dense Q) (s b : Time) (x₀ : ℤ) {W g G G' : ℝ}
    (hG : G' < G) :
    X.law {ω | ∃ a e t x c y q,
        HighPiece X.d (eClocks X ω) (sNoise X ω) s b x₀ W g G a e t x c y q} ≤
      X.law {ω | ∃ w ∈ wins X Q s b x₀ W g G', w.z ≤ WinScore (X.N ω) (X.B ω) w} := by
  refine measure_mono_ae ?_
  filter_upwards [search_event X.clocks.1] with ω hn h
  obtain ⟨a,e,t,x,c,y,q,h⟩ := h
  exact piece_wins X hn.1 hQ hG h

/-- (E:mix-n-f08-1), two paths: two high pieces without a common point have at most the square of
the chance of the window tests. -/
theorem pair_chance {Q : Set Time} (hQ : Dense Q) (cQ : Q.Countable) (s b : Time) (x₀ : ℤ)
    {W g G G' : ℝ} (hG : G' < G) :
    X.law {ω | ∃ a₁ e₁ t₁ x₁ c₁ y₁ q₁ a₂ e₂ t₂ x₂ c₂ y₂ q₂,
        HighPiece X.d (eClocks X ω) (sNoise X ω) s b x₀ W g G a₁ e₁ t₁ x₁ c₁ y₁ q₁ ∧
        HighPiece X.d (eClocks X ω) (sNoise X ω) s b x₀ W g G a₂ e₂ t₂ x₂ c₂ y₂ q₂ ∧
        ¬ ∃ v z, Visits X.d (eClocks X ω) (sNoise X ω) a₁ e₁ t₁ x₁ c₁ y₁ q₁ v z ∧
          Visits X.d (eClocks X ω) (sNoise X ω) a₂ e₂ t₂ x₂ c₂ y₂ q₂ v z} ≤
      X.law {ω | ∃ w ∈ wins X Q s b x₀ W g G', w.z ≤ WinScore (X.N ω) (X.B ω) w} ^ 2 := by
  have k := wins_countable X cQ s b x₀ W g G'
  rw [sq]
  refine le_trans (measure_mono_ae ?_)
    (powerDisjointUnion X.α X.pos _ _ k k S X.law X.N X.B X.clocks)
  filter_upwards [search_event X.clocks.1] with ω hn h
  obtain ⟨a₁,e₁,t₁,x₁,c₁,y₁,q₁,a₂,e₂,t₂,x₂,c₂,y₂,q₂,h₁,h₂,no⟩ := h
  exact pair_wins X hn.1 hQ hG h₁ h₂ no

end TetrominoDeposition.Mix
