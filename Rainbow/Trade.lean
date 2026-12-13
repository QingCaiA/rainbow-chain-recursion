import Rainbow.Discord
open Finset
namespace Rainbow.Nested
variable {V C : Type*} [DecidableEq V] [DecidableEq C] {c : V → V → C}
  {S R T U : Finset V} {B D : Finset C} {v w : V} {b A a t : ℕ}
  {F : V → Finset C}

noncomputable def tall (c : V → V → C) (S : Finset V) (B : Finset C) (b : ℕ) :=
  S.filter fun w => 400*b < (nbr c S B w).card

lemma tallRich (H : Caps c S B b A) (m : v ∈ tall c S B b) : v ∈ roots c S := by
  classical
  obtain ⟨vs,wide⟩ := mem_filter.mp m
  refine root_mem.mpr ⟨vs,?_⟩
  intro D size
  let N := nbr c S B v
  let Y := N.filter fun y => ¬FinishAt c N v 16 y
  let X := N.filter fun y => c v y ∈ D
  have yb : Y.card ≤ 1+2*(16+16*b+b)+2*16*b :=
    bridge_bad H vs (filter_subset _ _) (fun _ hy => (mem_filter.mp hy).2)
  have xb : X.card ≤ 15*b := by
    have sub : X ⊆ (B ∩ D).biUnion fun i => nbr c S {i} v := by
      intro x hx
      obtain ⟨p,q⟩ := mem_filter.mp hx
      obtain ⟨s,n,e⟩ := mem_nbr.mp p
      exact mem_biUnion.mpr ⟨_,mem_inter.mpr ⟨e,q⟩,mem_nbr.mpr ⟨s,n,mem_singleton_self _⟩⟩
    exact (card_le_card sub).trans ((card_biUnion_le_card_mul _ _ b fun i hi =>
      degree_bound H.sym vs (H.small _ (mem_inter.mp hi).1)).trans
        (Nat.mul_le_mul_right _ ((card_le_card inter_subset_right).trans size)))
  obtain ⟨y,hy,out⟩ := not_subset.mp (show ¬ N ⊆ X ∪ Y from fun incl => by
    have := (card_le_card incl).trans (card_union_le _ _)
    have := H.pos
    change 400*b < N.card at wide
    omega)
  have free : c v y ∉ D := fun e => out (mem_union_left _ (mem_filter.mpr ⟨hy,e⟩))
  have f : FinishAt c N v 16 y := of_not_not (fun e => out (mem_union_right _ (mem_filter.mpr ⟨hy,e⟩)))
  obtain ⟨x,hx,ne,l,r,p⟩ := f {y} (insert (c v y) D) (by simp)
    ((card_insert_le ..).trans (Nat.add_le_add_right size 1))
  obtain ⟨xs,vx,_⟩ := mem_nbr.mp hx
  obtain ⟨ys,vy,_⟩ := mem_nbr.mp hy
  simp only [mem_insert,mem_singleton,not_or] at ne l r
  exact ⟨y,x,⟨ys,xs,vy,vx,Ne.symm ne,Ne.symm r.1,Ne.symm l.1,p.symm⟩,free,r.2,l.2⟩

def DoubleHit (c : V → V → C) (F : V → Finset C) (v w : V) :=
  v=w ∨ c v w ∈ F v ∧ c v w ∈ F w

lemma trade (H : Caps c S B b A) (K : Caps c S D b A)
    (bad : ¬ Link c S R) (rs : R ⊆ S) (size : ∀ v, (F v).card ≤ 15) (h : Walls c S R F)
    (tiny : ∀ i ∈ D, mass c S {i} ≤ 2*a)
    (sub : T ⊆ R) (wide : ∀ w ∈ T, 16*b < (nbr c S B w).card)
    (many : 2*a < T.card) (hv : v ∈ R)
    (out : ∀ w ∈ T, ¬DoubleHit c F v w) :
    (nbr c S D v).card ≤ 400*b := by
  let N := nbr c S D v
  let M := fun w => N ∩ {y ∈ S | w ≠ y ∧ c w y = c v y}
  have row (w) (hw : w ∈ T) : N.card ≤ (M w).card + 200*b := by
    have vw : v ≠ w := fun e => out w hw (.inl e)
    have rw := sub hw
    by_cases a : c v w ∈ F v
    · have n : c w v ∉ F w := by
        rw [H.sym w v]
        exact fun e => out w hw (.inr ⟨a,e⟩)
      apply copyRow H K bad hv (rs hv) (rs rw) rw vw (wide _ hw) (size w)
      intro y ys p
      have z := h w (rs rw) v (rs hv) y ys (.inr (.inl hv)) ⟨rs hv,ys,vw.symm,p.lr,p.vr,
        by change c w v ≠ c w y;rw [H.sym w v];exact p.first,
        by change c w v ≠ c v y;rw [H.sym w v];exact p.spokes,p.second.symm⟩
      exact (z.resolve_left n).symm
    apply copyRow H K bad hv (rs hv) (rs rw) rw vw (wide _ hw) (size v)
    exact fun y ys p => (h v (rs hv) w (rs rw) y ys (.inr (.inl rw)) p).resolve_left a
  have eq : (∑ w ∈ T, (M w).card) =
      ∑ y ∈ N, (T.filter fun w => y ∈ S ∧ w ≠ y ∧ c w y = c v y).card := by
    simp only [M,card_eq_sum_ones,sum_filter,← filter_mem_eq_inter,mem_filter]
    rw [sum_comm]
  have total : (∑ w ∈ T, (M w).card) ≤ N.card*a := by
    rw [eq,← sum_const_nat (s := N) (f := fun _ => a) (fun _ _ => rfl)]
    apply sum_le_sum
    intro y hy
    obtain ⟨ys,_,col⟩ := mem_nbr.mp hy
    apply le_trans _ (degree_bound K.sym ys (tiny _ col))
    apply card_le_card
    intro w hw
    obtain ⟨wt,_,wy,e⟩ := mem_filter.mp hw
    exact mem_nbr.mpr ⟨rs (sub wt),wy.symm,mem_singleton.mpr ((K.sym _ _).trans e)⟩
  have sum := sum_le_sum row
  rw [sum_add_distrib,sum_const,sum_const,smul_eq_mul,smul_eq_mul] at sum
  change N.card ≤ 400*b
  apply Nat.le_of_mul_le_mul_left _ (show 0 < T.card by omega)
  linarith only [sum,total,Nat.mul_le_mul_left N.card many.le]


theorem crossing (H : Caps c S B b A) (K : Caps c S D b A)
    (tiny : ∀ i ∈ D, mass c S {i} ≤ 2*a) (ap : 0 < a) (tp : 0 < t) (ar : A ≤ t*a)
    (big : 1000*a ≤ (tall c S B b).card) (deep : 1000*t ≤ (tall c S D b).card) :
    Link c S (roots c S) := by
  classical
  by_contra bad
  obtain ⟨F,size,h⟩ := barriers H.sym bad
  obtain ⟨X,xs,xc⟩ := exists_subset_card_eq deep
  obtain ⟨Y,ys,yc⟩ := exists_subset_card_eq big
  have lift {T : Finset V} (s : T ⊆ S) : MapCap T id S 1 :=
    ⟨fun _ e => s e,fun v => card_le_one.mpr fun _ m _ n =>
      (mem_filter.mp m).2.trans (mem_filter.mp n).2.symm⟩
  have cost := mutualCost H (lift (xs.trans (filter_subset _ _))) (lift (ys.trans (filter_subset _ _)))
    F size tp (r:=2*a) (by linarith)
  obtain ⟨P,p,hit⟩ := cost
  have large (v) (vx : v ∈ X) : 500*a ≤ (Y.filter fun w => (v,w) ∈ P).card := by
    let T := Y.filter fun w => (v,w) ∉ P
    by_contra! few
    have split : (Y.filter fun w => (v,w) ∈ P).card + T.card ≥ Y.card := by
      apply le_trans _ (card_union_le _ _)
      apply card_le_card
      intro w hw
      by_cases l : (v,w) ∈ P
      · exact mem_union_left _ (mem_filter.mpr ⟨hw,l⟩)
      exact mem_union_right _ (mem_filter.mpr ⟨hw,l⟩)
    have z := trade (v:=v) (T:=T) H K bad (fun _ e => (root_mem.mp e).1) size h tiny
      (fun w e => tallRich H (ys (mem_filter.mp e).1))
      (fun w e => by have := (mem_filter.mp (ys (mem_filter.mp e).1)).2;omega)
      (by omega) (tallRich K (xs vx)) (fun w e f =>
        (mem_filter.mp e).2 (hit (v,w) (mem_product.mpr ⟨vx,(mem_filter.mp e).1⟩) f))
    exact not_le_of_gt (mem_filter.mp (xs vx)).2 z
  have eq : (∑ v ∈ X, (Y.filter fun w => (v,w) ∈ P).card) ≤ P.card := by
    simpa only [card_filter,sum_product] using card_le_card
      (show ((X ×ˢ Y).filter fun z => z ∈ P) ⊆ P from fun _ e => (mem_filter.mp e).2)
  have z := (sum_le_sum large).trans eq
  rw [sum_const,smul_eq_mul,xc] at z
  rw [xc,yc] at p
  linarith only [z,p,Nat.le_mul_of_pos_right t ap,Nat.mul_pos tp ap]
end Rainbow.Nested
