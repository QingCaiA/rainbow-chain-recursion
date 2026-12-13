import Rainbow.Conflict
open Finset
namespace Rainbow.Nested
variable {I V C : Type*} [DecidableEq V] [DecidableEq C]
  {E : Finset I} {x y : I → V} {S R : Finset V} {B : Finset C}
  {c : V → V → C} {F : V → Finset C} {b A d : ℕ}

lemma orient (H : Caps c S B b A) (a : MapCap E x S d) (g : MapCap E y S d)
    (inj : Set.InjOn (fun i => (x i,y i)) ↑E)
    (edge : ∀ i ∈ E, x i ≠ y i ∧ c (x i) (y i) ∈ B)
    (h : Walls c S R F) (size : ∀ v, (F v).card ≤ 16)
    (obs : ∀ w ∈ S, Few E (fun i => ¬Hit c F w (x i) ∧ ¬Hit c F w (y i)) (200*(d*b)))
    (bd : b ≤ d) (lim : S.card*A*d ≤ (d*b)^2)
    (T : Finset I) (t : T ⊆ E)
    (same : ∀ i ∈ T, ∀ j ∈ T, x i ∉ R ∨ x j ∈ R)
    (free : ∀ i ∈ T, c (x i) (y i) ∉ F (x i)) :
    T.card ≤ 1300*(d*b) := by
  have ob (w) (hw : w ∈ S) : Few T (fun i => ¬Hit c F w (x i) ∧ ¬Hit c F w (y i)) (200*(d*b)) := by
    obtain ⟨X,u,k⟩ := obs w hw
    exact ⟨X,u,fun i e => k i (t e)⟩
  have z := meet H (a.rest t) (g.rest t) (inj.mono t) (fun i e => (edge i (t e)).2) size ob bd lim
  have cost := (z x (a.rest t)).add (z y (g.rest t))
  have all := (cost.add cost.swap).bound (by
    rintro ⟨i,j⟩ p
    obtain ⟨u,v⟩ := mem_product.mp p
    by_contra! bad
    simp only [not_or] at bad
    have e := noClean H.sym h (a.sub _ (t u)) (g.sub _ (t u)) (a.sub _ (t v))
      (edge _ (t u)).1 (same _ u _ v) (free _ u) bad.1.1 bad.1.2 bad.2.1 bad.2.2
    have f := noClean H.sym h (a.sub _ (t v)) (g.sub _ (t v)) (a.sub _ (t u))
      (edge _ (t v)).1 (same _ v _ u) (free _ v) bad.2.1 bad.2.2 bad.1.1 bad.1.2
    exact bad.1.1 (.inr (.inl (.inr ⟨e,(H.sym ..) ▸ f⟩))))
  rw [card_product] at all
  by_contra! big
  have pos : 0 < d*b := Nat.mul_pos (H.pos.trans bd) H.pos
  linarith only [all,Nat.zero_le ((d*b)^2),Nat.mul_lt_mul_of_pos_right big pos,
    Nat.mul_lt_mul_of_pos_left big (by omega : 0 < T.card)]

set_option maxHeartbeats 850000 in
theorem lowIncidence (H : Caps c S B b A) (rs : R ⊆ S)
    (h : Walls c S R F) (size : ∀ v, (F v).card ≤ 15)
    (row : ∀ v ∈ S, (nbr c S B v).card ≤ d)
    (bd : b ≤ d) (lim : S.card*A*d ≤ (d*b)^2)
    (sq : S.card^2*b ≤ b^4) (sd : S.card ≤ A) :
    (∑ v ∈ R, (nbr c S B v).card) ≤ 4000*(d*b) := by
  classical
  let E := (R ×ˢ S).filter fun z => z.1 ≠ z.2 ∧ c z.1 z.2 ∈ B
  have eq : E.card = ∑ v ∈ R, (nbr c S B v).card := by
    simp only [E,nbr,card_filter,sum_product]
  have sub : E ⊆ pairs c S B := by
    rintro ⟨l,m⟩ e
    obtain ⟨a,f⟩ := mem_filter.mp e
    exact mem_pairs.mpr ⟨rs (mem_product.mp a).1,(mem_product.mp a).2,f⟩
  have p (i) (hi : i ∈ E) := mem_pairs.mp (sub hi)
  have edge (i) (hi : i ∈ E) := (p i hi).2.2
  have root (i) (hi : i ∈ E) := (mem_product.mp (mem_filter.mp hi).1).1
  have ax : MapCap E Prod.fst S d := by
    refine ⟨fun i hi => (p i hi).1,fun v => ?_⟩
    by_cases hv : v ∈ S
    · apply le_trans _ (row v hv)
      apply card_le_card_of_injOn Prod.snd
      · rintro ⟨l,m⟩ e
        obtain ⟨ee,g⟩ := mem_filter.mp e
        change l=v at g
        subst l
        exact mem_nbr.mpr (p _ ee).2
      exact fun _ h1 _ h2 e => Prod.ext ((mem_filter.mp h1).2.trans (mem_filter.mp h2).2.symm) e
    apply le_trans _ (Nat.zero_le d)
    apply (card_eq_zero.mpr _).le
    apply subset_empty.mp
    intro i hi
    obtain ⟨e,f⟩ := mem_filter.mp hi
    exact (hv (f ▸ (p i e).1)).elim
  have ay : MapCap E Prod.snd S d := by
    refine ⟨fun i hi => (p i hi).2.1,fun v => ?_⟩
    by_cases hv : v ∈ S
    · apply le_trans _ (row v hv)
      apply card_le_card_of_injOn Prod.fst
      · rintro ⟨l,m⟩ e
        obtain ⟨ee,g⟩ := mem_filter.mp e
        change m=v at g
        subst m
        obtain ⟨l',_,n,b'⟩ := p _ ee
        exact mem_nbr.mpr ⟨l',n.symm,by rw [H.sym];exact b'⟩
      exact fun _ h1 _ h2 e => Prod.ext e ((mem_filter.mp h1).2.trans (mem_filter.mp h2).2.symm)
    apply le_trans _ (Nat.zero_le d)
    apply (card_eq_zero.mpr _).le
    apply subset_empty.mp
    intro i hi
    obtain ⟨e,f⟩ := mem_filter.mp hi
    exact (hv (f ▸ (p i e).2.1)).elim
  have inj : Set.InjOn (fun i : V × V => (i.1,i.2)) ↑E := fun _ _ _ _ e => e
  have z : E.card ≤ S.card*A :=
    (card_le_card sub).trans ((mass_le ..).trans (by rw [pow_two];exact Nat.mul_le_mul_left _ sd))
  have l : 2*(S.card*((15+1)*(2*A)*d)) + E.card*d ≤ 100*(d*b)*(100*(d*b)) := by
    linarith only [lim,Nat.mul_le_mul_right d z,Nat.zero_le (S.card*A*d)]
  have ab : A ≤ d*b := H.sq.trans (by rw [pow_two]; exact Nat.mul_le_mul_right b bd)
  have obs (w : V) : ∃ Z : Finset C, F w ⊆ Z ∧ Z.card ≤ 16 ∧ (w ∈ S →
      Few E (fun i => w ≠ i.1 ∧ w ≠ i.2 ∧ c w i.1 ∉ Z ∧ c w i.2 ∉ Z) (200*(d*b))) := by
    by_cases ws : w ∈ S
    · obtain ⟨Z,t,k,bound⟩ := alignAt H ax ay inj edge root h size l w ws (row w ws)
      exact ⟨Z,t,k,fun _ => bound.weaken (by linarith only [ab,Nat.zero_le A])⟩
    exact ⟨F w,Subset.rfl,(size w).trans (by decide),fun hw => (ws hw).elim⟩
  choose G subG gs each using obs
  have walls : Walls c S R G := fun u hu v hv z hz hvz blade =>
    (h u hu v hv z hz hvz blade).imp (fun e => subG u e)
      (fun e => e.imp (fun p => subG u p) (fun p => subG u p))
  have hit (w) (hw : w ∈ S) : Few E (fun i => ¬Hit c G w i.1 ∧ ¬Hit c G w i.2) (200*(d*b)) := by
    apply (each w hw).imp
    simp only [Hit,not_or,ne_eq]
    tauto
  let U := E.filter fun i => c i.1 i.2 ∉ G i.1
  let T := E.filter fun i => c i.2 i.1 ∉ G i.2 ∧ i.2 ∈ R
  let Z := E.filter fun i => c i.2 i.1 ∉ G i.2 ∧ i.2 ∉ R
  have c1 : U.card ≤ 1300*(d*b) := orient H ax ay inj edge walls gs hit bd lim U
    (filter_subset _ _) (fun _ _ _ e => .inr (root _ (mem_filter.mp e).1)) (fun _ e => (mem_filter.mp e).2)
  have rev := orient H ay ax (fun _ h1 _ h2 e => inj h1 h2 (congrArg Prod.swap e))
    (fun i e => ⟨(edge i e).1.symm,by rw [H.sym];exact (edge i e).2⟩) walls gs
    (fun w hw => (hit w hw).imp (fun _ _ e => e.symm)) bd lim
  have c2 := rev T (filter_subset _ _) (fun _ _ _ e => .inr (mem_filter.mp e).2.2)
    (fun _ e => (mem_filter.mp e).2.1)
  have c3 := rev Z (filter_subset _ _) (fun _ e _ _ => .inl (mem_filter.mp e).2.2)
    (fun _ e => (mem_filter.mp e).2.1)
  let P := (pairs c S B).filter fun e => c e.1 e.2 ∈ G e.1 ∧ c e.1 e.2 ∈ G e.2
  have c4 : P.card ≤ 4*16*b^2 := double_bound H gs H.small sq
  have incl : E ⊆ U ∪ T ∪ Z ∪ P := by
    intro i e
    by_cases a : c i.1 i.2 ∈ G i.1
    · by_cases j : c i.1 i.2 ∈ G i.2
      · exact mem_union_right _ (mem_filter.mpr ⟨sub e,a,j⟩)
      rw [H.sym] at j
      by_cases f : i.2 ∈ R
      · exact mem_union_left _ (mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨e,j,f⟩)))
      exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨e,j,f⟩))
    exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨e,a⟩)))
  rw [← eq]
  exact (card_le_card incl).trans ((card_union_le _ _).trans (by
    linarith only [card_union_le U T,card_union_le (U ∪ T) Z,c1,c2,c3,c4,Nat.mul_le_mul_right b bd,Nat.zero_le (d*b)]))
end Rainbow.Nested
