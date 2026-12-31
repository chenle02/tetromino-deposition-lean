/-
Le Chen. The changed field has no contact at the raised level below the slab. Book, Chapter
15. A contact there gives two paths of opposite colours on disjoint launches, and each would
earn almost a full gain in the box.
-/
module

public import TetrominoDeposition.Cell.ContactColours
public import TetrominoDeposition.Cell.ContactAgain
public import TetrominoDeposition.Cell.PowerReturnBridge
public import TetrominoDeposition.Cell.SlabRise

@[expose] public section
noncomputable section

open Function Set

namespace TetrominoDeposition.Cell.ContactOnce

open Graphical IncrementSupply Competition Traced Return DisjCert ContactRaise

variable {n n' : Counts} {b : Marks} {B B' : Bits}

/-- A path is cut at the time u. The lower part uses launches of the path. -/
lemma used_split {s u : Time} (hsu : s ≤ u) {S : Finset Key} {y x q : ℤ} {w : Set Time}
    {cs : List ℤ} (h : UsedKeys n b s S y w cs x q) (hw : w ⊆ Ioi s) (hu : Ioc s u ⊆ w) :
    ∃ (z q₁ q₂ : ℤ) (cs₁ cs₂ : List ℤ) (S₂ : Finset Key), S₂ ⊆ S ∧
      Route n b u y (w ∩ Ioi u) cs₁ z q₁ ∧ UsedKeys n b s S₂ z (Ioc s u) cs₂ x q₂ ∧
      q = q₁ + q₂ := by
  induction h with
  | @stop x w none =>
    exact ⟨x,0,0,[],[],∅,Subset.rfl,.stop fun v hv => none v hv.1,.stop fun v hv => none v (hu hv),
      (zero_add _).symm⟩
  | @step x w v a g c cs y z S hv fire hit last read tail ih =>
    by_cases hvu : v ≤ u
    · exact ⟨x,0,_,[],_,_,Subset.rfl,
        .stop fun r hr hc => ((last r hr.1 hc).trans hvu).not_gt hr.2,
        .step ⟨hw hv,hvu⟩ fire hit (fun r hr => last r (hu hr)) read tail, (zero_add _).symm⟩
    · have huv := not_le.1 hvu
      obtain ⟨z',q₁,q₂,cs₁,cs₂,S₂,hS,h₁,h₂,rfl⟩ :=
        ih (fun _ hr => hr.1) fun r hr => ⟨hr.1,hr.2.trans_lt huv⟩
      have e : Ioo s v ∩ Ioi u = Ioo u v := by
        ext r
        exact ⟨fun h => ⟨h.2,h.1.2⟩, fun h => ⟨⟨hsu.trans_lt h.1,h.2⟩,h.1⟩⟩
      rw [e] at h₁
      exact ⟨z',_,q₂,c :: cs₁,cs₂,S₂,hS.trans (Finset.subset_insert _ _),
        .step ⟨hv,huv⟩ fire hit (fun r hr => last r hr.1) read h₁, h₂, (add_assoc _ _ _).symm⟩

/-- The time of a launch used by a path. -/
lemma key_time {s : Time} {S : Finset Key} {y x q : ℤ} {w : Set Time} {cs : List ℤ}
    (h : UsedKeys n b s S y w cs x q) {κ : Key} (hκ : κ ∈ S) :
    ∃ u, ring n κ.1 u ∧ κ.2 = leftLim (n κ.1) u ∧ (u ∈ w ∨ s < u) := by
  induction h with
  | stop none => simp at hκ
  | @step x w v a g c cs y z S hv fire hit last read tail ih =>
    rcases Finset.mem_insert.mp hκ with rfl | hS
    · exact ⟨v,fire.1,rfl,.inl hv⟩
    · obtain ⟨u,h₁,h₂,h₃⟩ := ih hS
      exact ⟨u,h₁,h₂,.inr (h₃.elim (fun k => k.1) id)⟩

lemma uses_time {σ : Time} {S : Finset Key} {y x q : ℤ} {w : Set Time} (hw : w ⊆ Ici σ)
    (h : Uses n B σ w y x q S) {κ : Key} (hκ : κ ∈ S) :
    ∃ u, ring n κ.1 u ∧ κ.2 = leftLim (n κ.1) u ∧ σ ≤ u := by
  obtain ⟨z,r,p,cs₁,cs₂,S₁,S₂,h₁,h₂,-,rfl⟩ := h
  rcases Finset.mem_union.1 hκ with k | k
  · obtain ⟨u,g₁,g₂,g₃⟩ := key_time h₁ k
    exact ⟨u,g₁,g₂,g₃.elim (fun m => hw m.1) le_of_lt⟩
  · obtain ⟨u,g₁,g₂,g₃⟩ := key_time h₂ k
    exact ⟨u,g₁,g₂,g₃.elim (fun m => hw m.1) le_of_lt⟩

variable {s s₁ s' t R e ℓ : Time} {i x₀ : ℤ} {ρ h C C₃ ε v g : ℝ} {w : ℕ}

/-- A path of the changed field from the output o that beats the old best score
by g and the loss earns g above speed in the box, on launches of its own. -/
lemma one_piece (hn : good n) (hn' : good n') (hS : Slab.Smooth n B s R i ρ h C) (hC : 0 ≤ C)
    (hh : 0 ≤ h) (hRe : s - R ≤ e) (hes : e + ℓ ≤ s₁) (hs : s₁ ≤ s) (hst : s ≤ t)
    (hx₀ : |(x₀:ℝ) - i| + w + 1 ≤ ρ) (hv : 0 ≤ v) (hε : 0 ≤ ε)
    (hcon : ConnectedSlab n B v e ℓ x₀ (w+1) ε C₃)
    (hZ : ∀ p r g, (p,r) ∉ Slab.Box x₀ w e ℓ → fires n' (marks B') p r g → fires n (marks B) p r g)
    (hA : SameAfter s₁ (fieldOf n B) (fieldOf n' B')) (hs' : s' ≤ e) (hg : 0 ≤ g)
    {S : Finset Key} {o k p : ℤ} {cs : List ℤ}
    (hp : UsedKeys n' (marks B') s' S o (Ioc s' t) cs k p)
    (hbig : rest n (marks B) t o + g + ((1+v)*(ε*ℓ) + (2*w + 1 + h)) <
      p + rest n' (marks B') s' k) :
    ∃ (y₁ : ℤ) (σ τ : Time) (x₂ Q : ℤ) (S₂ : Finset Key), S₂ ⊆ S ∧
      |(y₁:ℝ) - x₀| ≤ w ∧ e ≤ σ ∧ σ ≤ τ ∧ τ ≤ e + ℓ ∧ Return.Window σ τ (Icc σ τ) ∧
      Uses n' B' σ (Icc σ τ) y₁ x₂ Q S₂ ∧ v * ((τ:ℝ) - σ) + g ≤ Q := by
  have hes₁ : e ≤ s₁ := le_self_add.trans hes
  have hs₁ : s' ≤ s₁ := hs'.trans hes₁
  have hs₁t : s₁ ≤ t := hs.trans hst
  obtain ⟨z,q₁,q₂,cs₁,cs₂,S₁,hS₁,r₁,u₂,rfl⟩ := used_split hs₁ hp (fun _ hr => hr.1)
    fun r hr => ⟨hr.1,hr.2.trans hs₁t⟩
  have ew : Ioc s' t ∩ Ioi s₁ = Ioc s₁ t := by
    ext r
    exact ⟨fun h => ⟨h.2,h.1.2⟩, fun h => ⟨⟨hs₁.trans_lt h.1,h.2⟩,h.1⟩⟩
  rw [ew] at r₁
  -- above s₁ the path is a path of the old field
  have up : rest n (marks B) s₁ z + q₁ ≤ rest n (marks B) t o := by
    refine Slab.rest_add hn hs₁t ?_
    rw [← passage_same hn.1 hn'.1 hA]
    exact best_weight hn' hs₁t ⟨cs₁,r₁⟩
  -- below s' it is continued to the time zero
  obtain ⟨y₀,r₀,hr₀,hle⟩ := flat_start (b := marks B') (i := k) hn' (zero_le (a := s'))
  rw [← Slab.rest_eq hn'] at hle
  obtain ⟨cs₀,hcs₀⟩ := passage_route hn' zero_le hr₀
  obtain ⟨L,hL⟩ := Slab.used_of_route hcs₀
  have full := usedKeys_rebase (zero_le (a := s')) u₂ (fun _ hr => hr.1) hL
  rw [union_comm, Ioc_union_Ioc_eq_Ioc zero_le hs₁] at full
  have loss : 0 ≤ (1+v)*(ε*ℓ) + (2*w + 1 + h) := by positivity
  push_cast at hbig
  rcases Slab.portion hn hn' hS hC hh hRe hes hs hx₀ hv hε hcon hZ full with m |
    ⟨σ,τ,y₁,x₂,Q,S₂,m₁,m₂,m₃,m₄,-,m₅,m₆,m₇,-⟩
  · push_cast at m
    linarith
  push_cast at m₇
  refine ⟨y₁,σ,τ,x₂,Q,S₂,fun κ hκ => ?_,m₄,m₁.le,m₂,m₃,⟨Ioo_subset_Icc_self,Subset.rfl⟩,m₆,
    by linarith⟩
  rcases Finset.mem_union.1 (m₅ hκ) with k₁ | k₁
  · exact hS₁ k₁
  -- a launch used in the box is after e, one used below s' is not
  obtain ⟨u,a₁,a₂,a₃⟩ := uses_time Icc_subset_Ici_self m₆ hκ
  obtain ⟨u',-,-,-,-,-,⟨r,hr,hur⟩,c₁,c₂,-⟩ := ContactColours.key_split Ioc_subset_Ioi_self hL k₁
  have := ContactColours.same_launch hn'.1 a₁ c₁ (a₂.symm.trans c₂)
  subst this
  exact absurd (((m₁.trans_le a₃).trans_le (hur.trans hr.2))) (not_lt.2 hs')

lemma of_coe_add {V : WithBot ℝ} {D r : ℝ} (h : (D : WithBot ℝ) ≤ V + (r : WithBot ℝ)) :
    ∃ u : ℝ, V = u ∧ D ≤ u + r := by
  cases V with
  | bot => exact absurd h (by rw [WithBot.bot_add]; exact not_le.mpr (WithBot.bot_lt_coe _))
  | coe u => exact ⟨u,rfl,by rw [← WithBot.coe_add] at h; exact WithBot.coe_le_coe.1 h⟩

lemma lift_eq {V : WithBot ℤ} {u : ℝ} (h : lift V = u) : ∃ p : ℤ, V = p ∧ (p:ℝ) = u := by
  cases V with
  | bot => exact absurd h.symm (WithBot.coe_ne_bot)
  | coe p => exact ⟨p,rfl,WithBot.coe_injective h⟩

/-- No time up to the bottom e of the slab is a contact of the changed field at a
level D above the old best score by g and the loss, if no two paths on disjoint
launches each earn g above speed in the box. -/
theorem no_later (hn : good n) (hn' : good n') (hS : Slab.Smooth n B s R i ρ h C) (hC : 0 ≤ C)
    (hh : 0 ≤ h) (hRe : s - R ≤ e) (hes : e + ℓ ≤ s₁) (hs : s₁ ≤ s) (hst : s ≤ t)
    (hx₀ : |(x₀:ℝ) - i| + w + 1 ≤ ρ) (hv : 0 ≤ v) (hε : 0 ≤ ε)
    (hcon : ConnectedSlab n B v e ℓ x₀ (w+1) ε C₃)
    (hZ : ∀ p r g, (p,r) ∉ Slab.Box x₀ w e ℓ → fires n' (marks B') p r g → fires n (marks B) p r g)
    (hA : SameAfter s₁ (fieldOf n B) (fieldOf n' B')) (hs' : s' ≤ e) (hg : 0 ≤ g)
    (hno : ¬ ExceedsTwice n' B' v e ℓ x₀ w g) {y a : ℤ} (hy : 1 ≤ y) {D : ℝ}
    (hD : best n (marks B) t y a + g + ((1+v)*(ε*ℓ) + (2*w + 1 + h)) < D) :
    ¬ Contact n' (marks B') t s' y a (best n' (marks B') t y a - D) := by
  intro hc
  have hs't : s' ≤ t := hs'.trans (le_self_add.trans (hes.trans (hs.trans hst)))
  unfold Contact at hc
  rw [sub_sub_cancel] at hc
  obtain ⟨c₀,c₁⟩ := hc
  obtain ⟨hl,hr⟩ := ContactStart.cut_colours (B := B') (a := a) hn' hs't hy
  rw [total, joint, max_eq_left hl] at c₀
  rw [total, joint, max_eq_right hr] at c₁
  obtain ⟨u₀,e₀,d₀⟩ := of_coe_add c₀
  obtain ⟨u₁,e₁,d₁⟩ := of_coe_add c₁
  obtain ⟨u₂,e₂,d₂⟩ := of_coe_add (D := u₁) e₁.ge
  obtain ⟨p,hp,rfl⟩ := lift_eq e₀
  obtain ⟨q,hq,rfl⟩ := lift_eq e₂
  obtain ⟨cs₁,h₁⟩ := passage_route hn' hs't hp
  obtain ⟨cs₂,h₂⟩ := passage_route hn' hs't hq
  obtain ⟨S₁,j₁⟩ := Slab.used_of_route h₁
  obtain ⟨S₂,j₂⟩ := Slab.used_of_route h₂
  have hd := ContactColours.colours_disjoint hn' hs't hy j₁ j₂ hp hq
  have b₀ : rest n (marks B) t 0 ≤ best n (marks B) t y a := le_max_left _ _
  have b₁ : a + rest n (marks B) t y ≤ best n (marks B) t y a := le_max_right _ _
  obtain ⟨y₁,σ₁,τ₁,x₁,Q₁,T₁,k₁,m₁⟩ := one_piece hn hn' hS hC hh hRe hes hs hst hx₀ hv hε hcon hZ hA
    hs' hg j₁ (by linarith)
  obtain ⟨y₂,σ₂,τ₂,x₂,Q₂,T₂,k₂,m₂⟩ := one_piece hn hn' hS hC hh hRe hes hs hst hx₀ hv hε hcon hZ hA
    hs' hg j₂ (by linarith)
  exact hno ⟨y₁,y₂,σ₁,τ₁,σ₂,τ₂,Icc σ₁ τ₁,Icc σ₂ τ₂,x₁,Q₁,x₂,Q₂,T₁,T₂,
    Finset.disjoint_of_subset_left k₁ (Finset.disjoint_of_subset_right k₂ hd),m₁,m₂⟩

end TetrominoDeposition.Cell.ContactOnce
