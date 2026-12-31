/-
Le Chen. The new event of one window. Each word made from a marked old window has its first
crossing at the same launch, with the same site and the same box, and gains at least g at the
same price.
-/
module

public import TetrominoDeposition.Mix.WindowOld
public import TetrominoDeposition.Mix.WindowSlab

@[expose] public section
noncomputable section

namespace TetrominoDeposition.Mix

open Graphical Cell Competition

variable {y i j m c n : ℤ} {u b g : ℝ} {K l k M : ℕ} {U V V' R A A' D D' S w w' : List Launch}

lemma boxPart_split {X Y : List (Label (K+1))} {a : Label (K+1)}
    (h : boxPart m K V = X ++ a :: Y) :
    ∃ A S, V = A ++ decode (m+1) a :: S ∧ boxPart m K A = X ∧ boxPart m K S = Y := by
  obtain ⟨A,T,rfl,h₁,h₂⟩ := List.filterMap_eq_append_iff.1 h
  obtain ⟨B,z,S,rfl,h₃,h₄,h₅⟩ := List.filterMap_eq_cons_iff.1 h₂
  refine ⟨A ++ B,S,by rw [decode_code h₄,List.append_assoc],?_,h₅⟩
  have : boxPart m K B = [] := List.filterMap_eq_nil_iff.2 h₃
  rw [boxPart_append,this,List.append_nil]
  exact h₁

lemma boxPart_outer (V : List Launch) : boxPart m K (outerPart m K V) = [] := by
  refine List.filterMap_eq_nil_iff.2 fun z hz => ?_
  simpa using (List.mem_filter.1 hz).2

lemma outer_outer (V : List Launch) : outerPart m K (outerPart m K V) = outerPart m K V :=
  List.filter_filter.trans (by simp [outerPart])

lemma boxPart_cons {z : Launch} {a : Label (K+1)} (h : boxCode m K z = some a) :
    boxPart m K (z :: V) = a :: boxPart m K V := by simp [boxPart,h]

lemma outer_cons {z : Launch} {a : Label (K+1)} (h : boxCode m K z = some a) :
    outerPart m K (z :: V) = outerPart m K V := by simp [outerPart,h]

/-- A sticky launch of the box is fixed by the number of sticky box letters before it. -/
lemma same_place {z : Launch} {a : ZMod (K+1)} (ha : boxCode m K z = some (a,true))
    (h : A ++ z :: D = A' ++ z :: D')
    (hs : (shape (boxPart m K A)).2.length = (shape (boxPart m K A')).2.length) : A = A' := by
  have key {A A' X D D' : List Launch} (e : A' = A ++ X) (e' : z :: D = X ++ z :: D')
      (hs : (shape (boxPart m K A)).2.length = (shape (boxPart m K A')).2.length) : A = A' := by
    cases X with
    | nil => rw [e,List.append_nil]
    | cons x X =>
      obtain ⟨rfl,-⟩ := List.cons.inj e'
      rw [e,boxPart_append,boxPart_cons ha,shape_append] at hs
      simp only [List.length_append,List.length_cons] at hs
      omega
  rcases List.append_eq_append_iff.1 h with ⟨X,e,e'⟩|⟨X,e,e'⟩
  · exact key e e' hs
  · exact (key e e' hs.symm).symm

/-- Paring keeps the sticky launches. -/
lemma pare_sticky {I : Set ℤ} (h : Pare I k w w') (z : Option ℤ) :
    (z,true) ∈ w' ↔ (z,true) ∈ w := by
  induction h with
  | nil => rfl
  | sticky a _ ih => simp only [List.mem_cons,ih]
  | run hA hA' _ _ _ ih =>
    have h₁ := fun h => hA (z,true) h
    have h₂ := fun h => hA' (z,true) h
    simp only [List.mem_append,ih]
    constructor
    · rintro (h|h)
      · cases h₂ h
      · exact Or.inr h
    · rintro (h|h)
      · cases h₁ h
      · exact Or.inr h

lemma quiet_same (h : ∀ j : ℤ, (some j,true) ∈ V ↔ (some j,true) ∈ V') :
    Quiet n V ↔ Quiet n V' := by
  have key {V V' : List Launch} (h : ∀ j : ℤ, (some j,true) ∈ V ↔ (some j,true) ∈ V')
      (q : Quiet n V) : Quiet n V' := by
    rintro ⟨_|j,e⟩ hz he
    · simp
    · obtain rfl : e = true := he
      exact q _ ((h j).2 hz) rfl
  exact ⟨key h,key fun j => (h j).symm⟩

lemma box_same (h : ∀ j : ℤ, (some j,true) ∈ V ↔ (some j,true) ∈ V') :
    BoxAt V l c m n ↔ BoxAt V' l c m n := by
  simp only [BoxAt,quiet_same h]

/-- The mark of an old window: the box shapes before and after the crossing launch i, the label
of i, and the label z of the site c. -/
def Marked (m : ℤ) (K : ℕ) (V A : List Launch) (i c : ℤ) (μ : Mark (ZMod (K+1))) : Prop :=
  ∃ D, V = A ++ (some i,true) :: D ∧ shape (boxPart m K A) = (μ.n,μ.t) ∧
    shape (boxPart m K D) = (μ.n',μ.t') ∧ boxCode m K (some i,true) = some (μ.i,true) ∧
    μ.z.val < K ∧ c = m+1+μ.z.val

/-- **new_in.** The old window V has its first crossing at i, in the box (m,m+K], with a price gap
of at most g. The window V' has the same launches outside the box, and its box word is made from
the mark of V with a lead w of at least 2g. Then V' satisfies the new event, with the same launch,
site and box, and its crossing launch comes after n₀ box letters, as the mark says. -/
theorem new_in (hm : MixSwap) (hx : CrossSwap) (hc : CoreSwap) (hy : 1 ≤ y) (hu : 0 ≤ u)
    (hl : 2 ≤ l) (ho : CrossesIn y u b U V R A i)
    (hb : BoxAt V l (crossSite y u b (U ++ A) i) m (m+K))
    (hg : suffixHeight u (U ++ V ++ R) y - u*y + b - suffixHeight u (U ++ V ++ R) 0 ≤ g)
    {W : ℕ} (hW : 2*g ≤ W) (μ : Mark (ZMod (K+1)))
    (hμ : Marked m K V A i (crossSite y u b (U ++ A) i) μ) {n₀ : ℕ}
    (mk : μ.makes ((K:ℕ) : ZMod (K+1)) W n₀ (boxPart m K V'))
    (hO : outerPart m K V' = outerPart m K V) :
    netGain y u b g (U ++ V' ++ R) ∧ BoxAt V' l (crossSite y u b (U ++ A) i) m (m+K) ∧
      ∃ A', CrossesIn y u b U V' R A' i ∧
        crossSite y u b (U ++ A') i = crossSite y u b (U ++ A) i ∧ (boxPart m K A').length = n₀ := by
  obtain ⟨D,hV,s₁,s₂,hi,hz,hcz⟩ := hμ
  obtain ⟨q,U₁,V₁,f,⟨e₁,e₂,e₃,e₄,e₅⟩,⟨k₁,k₂,-⟩,hn,hU,hV₁,hW',hf,hM⟩ := mk
  let o : ZMod (K+1) := ((K:ℕ) : ZMod (K+1))
  let z₀ : Launch := (some i,true)
  let I := Set.Ioc m (m+(K:ℤ))
  have hz₀ : decode (m+1) (q.i,true) = z₀ := by rw [e₃]; exact decode_code hi
  have hi' : boxCode m K z₀ = some (q.i,true) := by rw [e₃]; exact hi
  have q₁ := hb.1.2.1
  have q₂ := hb.2.2.1
  -- the new window: before the launch, the slab with outer letters, and the rest
  obtain ⟨w',S,hV',b₁,b₂⟩ := boxPart_split hW'
  rw [hz₀] at hV'
  obtain ⟨S₁,S₂,hS,b₃,b₄⟩ := List.filterMap_eq_append_iff.1 b₂
  change boxPart m K S₁ = _ at b₃
  change boxPart m K S₂ = _ at b₄
  let v' := outerPart m K S₁ ++ S₂
  have b₅ : boxPart m K v' = V₁ := by rw [boxPart_append,boxPart_outer,b₄]; rfl
  have o₅ : outerPart m K v' = outerPart m K S := by
    rw [outer_append,outer_outer,hS,outer_append]
  -- an old window with the same outer letters
  obtain ⟨w,p₁,t₁,o₁⟩ := thicken_pare w' q.n q.k q.D k₁ (by rw [b₁,hU])
  obtain ⟨v,p₂,t₂,o₂⟩ := thicken_pare v' q.n' q.k' q.D' k₂ (by rw [b₅,hV₁])
  let V₀ := w ++ z₀ :: v
  have hs₀ : shape (boxPart m K V) = shape (boxPart m K V₀) := by
    rw [hV,boxPart_append,boxPart_append,boxPart_cons hi,boxPart_cons hi',shape_append,
      shape_append,s₁,s₂,t₁,t₂,e₁,e₂,e₃,e₄,e₅]
  have ho₀ : outerPart m K V = outerPart m K V₀ := by
    rw [← hO,hV',outer_append,outer_append,outer_cons hi',outer_cons hi',o₁,o₂,o₅]
  obtain ⟨pm,hh,hr⟩ := old_shape (b:=b) hm hx hy hu q₁ q₂ ho₀ hs₀ U R
  obtain ⟨A₂,⟨D₂,hA₂,fA₂⟩,cA₂,sA₂⟩ := hr A i ho
  have hwA : A₂ = w := by
    refine same_place hi' (D:=D₂) (D':=v) hA₂.symm ?_
    rw [sA₂ (by rw [hi]; rfl),s₁,t₁,e₂]
  subst hwA
  obtain rfl : D₂ = v := by
    have := List.append_cancel_left hA₂
    exact (List.cons.inj this).2.symm
  have r₁ : Quiet m V₀ := (quiet_perm pm).1 q₁
  have r₂ : Quiet (m+K) V₀ := (quiet_perm pm).1 q₂
  have hseal : Sealed I V₀ := quiet_sealed r₁ r₂
  let c := crossSite y u b (U ++ A) i
  have hc₁ : m+2 ≤ c ∧ c+2 ≤ m+K := by
    have h₁ := hb.1.1
    have h₂ := hb.2.1
    change m+l ≤ c at h₁
    change c+l ≤ m+K at h₂
    omega
  have cut₂ : (send ((U ++ A₂).foldl send (runPair y u b)) (some i,true)).cut+1 =
      m+1+μ.z.val := cA₂.trans hcz
  have hz' : μ.z ≠ o := by
    intro e
    rw [e,ZMod.val_natCast_of_lt (Nat.lt_succ_self K)] at hz
    exact lt_irrefl _ hz
  obtain ⟨As,Bs,a₁,a₂,a₃,a₄,a₅,a₆,a₇⟩ := slab_counts (m:=m) q.a q.b W μ.z hz' f hf
  have hin : m+1+(μ.z.val:ℤ) ∈ I := by
    rw [Set.mem_Ioc]
    omega
  have cr := window_crosses (b:=b) hy U R As Bs i a₁ a₂ p₁ p₂ hseal hM fA₂.1 fA₂.2
    (by rw [cut₂]; exact hin) a₄ a₅ (by rw [cut₂]; exact a₆)
  have pr := window_profit (b:=b) hy hu U R As Bs i a₁ a₂ p₁ p₂ hseal hM fA₂.1 fA₂.2
    (by rw [cut₂]; exact hin) a₄ a₅ (by rw [cut₂]; exact a₆)
  rw [cut₂] at pr
  -- the new window with the outer letters behind the slab
  let T := boxLaunches m K (slabList q.a q.b o f)
  let V₂ := w' ++ z₀ :: (T ++ v')
  have bT : boxPart m K T = slabList q.a q.b o f := boxPart_launches _
  have oT : outerPart m K T = [] := outside_launches _
  have eU (X : List Launch) : U ++ (w' ++ z₀ :: X) ++ R = (U ++ w') ++ z₀ :: (X ++ R) := by simp
  have hslab : T ++ v' ++ R = slab As Bs (v' ++ R) := by rw [List.append_assoc]; exact a₃ _
  have sticky (z : Launch) (hz : z ∈ T) (he : z.2 = true) : z.1 = none := by
    obtain ⟨a,ha,rfl⟩ := List.mem_map.1 hz
    have ha' : a.2 = true := he
    have : a = (o,true) := by
      rcases List.mem_append.1 ha with h|h
      · rw [stays_flat _ a h] at ha'
        cases ha'
      · rcases List.mem_cons.1 h with h|h
        · exact h
        · rw [stays_flat _ a h] at ha'
          cases ha'
    subst this
    simp [decode,o,ZMod.val_natCast_of_lt (Nat.lt_succ_self K)]
  have same (j : ℤ) : (some j,true) ∈ V₀ ↔ (some j,true) ∈ V₂ := by
    have hT : (some j,true) ∉ T := fun h => by cases sticky _ h rfl
    simp only [V₀,V₂,List.mem_append,List.mem_cons,hT,false_or,pare_sticky p₁,pare_sticky p₂]
  have x₂ : CrossesIn y u b U V₂ R w' i := ⟨T ++ v',rfl,by rw [hslab]; exact cr.1⟩
  have bV : boxPart m K V₂ = boxPart m K V' := by
    rw [hW',boxPart_append,boxPart_cons hi',boxPart_append,bT,b₁,b₅]
  have oV : outerPart m K V₂ = outerPart m K V' := by
    rw [hV',outer_append,outer_append,outer_cons hi',outer_cons hi',outer_append,oT,o₅]
    rfl
  obtain ⟨pm₂,hh₂,hr₂⟩ := old_shape (b:=b) hm hx hy hu ((quiet_same same).1 r₁)
    ((quiet_same same).1 r₂) oV (congrArg shape bV) U R
  obtain ⟨A₃,x₃,c₃,s₃⟩ := hr₂ w' i x₂
  have hA₃ : A₃ = w' := by
    obtain ⟨D₃,h₃,-⟩ := x₃
    exact same_place hi' (h₃.symm.trans hV') (by rw [s₃ (by rw [hi]; rfl)])
  subst hA₃
  have site : crossSite y u b (U ++ A₃) i = c := cr.2.trans cA₂
  refine ⟨?_,((box_perm pm).trans ((box_same same).trans (box_perm pm₂))).1 hb,A₃,x₃,site,
    by rw [b₁,hn]⟩
  -- the prices
  have rq₁ : Quiet m V' := (quiet_perm pm₂).1 ((quiet_same same).1 r₁)
  have rq₂ : Quiet (m+K) V' := (quiet_perm pm₂).1 ((quiet_same same).1 r₂)
  have sub : ∀ z ∈ S₁, z ∈ V' := fun z hz => by
    rw [hV',hS]
    simp [hz]
  let p := send ((U ++ A₃).foldl send (runPair y u b)) z₀
  have hp : p.cut+1 = c := site
  have out := slab_out (u:=u) (p:=p) hc (by rw [hp]; exact hc₁.1) (by rw [hp]; omega)
    (fun z hz => rq₁ z (sub z hz)) (fun z hz => rq₂ z (sub z hz)) (fun z hz hb' he => by
      obtain ⟨a,ha⟩ := Option.isSome_iff_exists.1 hb'
      have h₁ : a ∈ boxPart m K S₁ := List.mem_filterMap.2 ⟨z,hz,ha⟩
      rw [b₃] at h₁
      refine sticky z ?_ he
      rw [← decode_code ha]
      exact List.mem_map_of_mem h₁) (S₂ ++ R)
  rw [b₃] at out
  have line : lineHeight u (runPair y u b) (U ++ V' ++ R) =
      lineHeight u (runPair y u b) (U ++ V₂ ++ R) := by
    have h₁ : U ++ V' ++ R = ((U ++ A₃) ++ [z₀]) ++ (S₁ ++ (S₂ ++ R)) := by rw [hV',hS]; simp
    have h₂ : U ++ V₂ ++ R = ((U ++ A₃) ++ [z₀]) ++ (T ++ (outerPart m K S₁ ++ (S₂ ++ R))) := by
      simp [V₂,v']
    rw [h₁,h₂]
    refine line_prefix _ ?_
    rw [List.foldl_append]
    exact out
  have low : priced y u b (keepOrdinary (U ++ V' ++ R)) =
      priced y u b (keepOrdinary (U ++ V₂ ++ R)) := by
    change max (suffixHeight u (U ++ V' ++ R) 0) (suffixHeight u (U ++ V' ++ R) y - u*y + b) =
      max (suffixHeight u (U ++ V₂ ++ R) 0) (suffixHeight u (U ++ V₂ ++ R) y - u*y + b)
    rw [hh₂,hh₂]
  have high : priced (y+1) u b (lineWord (runPair y u b) (U ++ V' ++ R)) =
      priced (y+1) u b (lineWord (runPair y u b) (U ++ V₂ ++ R)) := by
    change max (lineHeight u (runPair y u b) (U ++ V' ++ R) 0)
        (lineHeight u (runPair y u b) (U ++ V' ++ R) (y+1) - u*(y+1:ℤ) + b) =
      max (lineHeight u (runPair y u b) (U ++ V₂ ++ R) 0)
        (lineHeight u (runPair y u b) (U ++ V₂ ++ R) (y+1) - u*(y+1:ℤ) + b)
    rw [line]
  have e₀ : U ++ V₀ ++ R = (U ++ A₂) ++ (some i,true) :: (D₂ ++ R) := by simp [V₀,z₀]
  have e₂' : U ++ V₂ ++ R = (U ++ A₃) ++ (some i,true) :: slab As Bs (v' ++ R) := by
    rw [← hslab]
    exact eU _
  rw [← hh y,← hh 0,e₀] at hg
  unfold netGain
  rw [low,high,e₂']
  linarith

end TetrominoDeposition.Mix
