import Rainbow.Relay

open Finset
namespace Rainbow.Long
open Nested
variable {V C : Type*} [DecidableEq V] [DecidableEq C]
  {S T X Y Z : Finset V} {B D F : Finset C} {c : V → V → C}
  {v w y z x : V} {b A d q a t : ℕ}

variable {U : V → Finset V} {f : V → Finset C} {i : C}

def Adj (c : V → V → C) (S : Finset V) (U : V → Finset V) (z v : V) :=
  Strong c S v ∧ v ∉ U z ∧ ∃ j, Port c S z v j

lemma surround (H : Caps c S B b A) (K : Caps c S D d A) (g : Fans c S D z Y d)
    (tiny : ∀ i ∈ D, mass c S {i} ≤ 2*a) (budget : A ≤ a*d)
    (sub : T ⊆ S) (wide : ∀ w ∈ T, 10000*b < (nbr c S B w).card)
    (side : ∀ w ∈ T, SparseSide c S Y B w b d) (db : d ≤ b)
    (stop : ∀ x, Stop c S x (U x) (f x)) :
    ∃ X ⊆ T, T.card ≤ X.card + (3*a+16) ∧ ∀ w ∈ X, Adj c S U z w := by
  classical
  let X := T.filter (Adj c S U z)
  let E := insert z (U z)
  let L := (T \ X) \ E
  have ls : L ⊆ T := sdiff_subset.trans sdiff_subset
  have bound : L.card ≤ 3*a := by
    apply limited H K g tiny budget (ls.trans sub) (fun w hw => wide w (ls hw))
      (fun w hw => side w (ls hw)) db (F:=∅) (by simp)
    intro w hw
    obtain ⟨a,e⟩ := mem_sdiff.mp hw
    simp only [E,mem_insert,not_or] at e
    refine ⟨Ne.symm e.1,∅,Subset.rfl,by simp,fun i p => ?_⟩
    have l := wide w (ls hw)
    exact ((mem_sdiff.mp a).2 (mem_filter.mpr ⟨ls hw,
      firm H (sub (ls hw)) (by omega),e.2,i,p⟩)).elim
  have s : T ⊆ X ∪ E ∪ L := by
    intro v h
    simp only [L,mem_union,mem_sdiff,h]
    tauto
  have p : E.card ≤ 16 := (card_insert_le ..).trans (by have := (stop z).1;omega)
  refine ⟨X,filter_subset _ _,?_,fun _ h => (mem_filter.mp h).2⟩
  have := card_le_card s
  have := card_union_le (X ∪ E) L
  have := card_union_le X E
  omega

lemma shared (sc : ∀ u v, c u v = c v u) (bad : Short c S)
    (stop : ∀ x, Stop c S x (U x) (f x)) (az : Strong c S z)
    (a : Adj c S U z v) (b : Adj c S U z w)
    (vw : v ∉ U w) (wv : w ∉ U v) (p : Port c S v w i) :
    i ∈ (f v ∪ f z) ∩ (f w ∪ f z) := by
  by_cases k : i ∈ f z
  · exact mem_inter.mpr ⟨mem_union_right _ k,mem_union_right _ k⟩
  have small {v w} (a : Adj c S U z v) (b : Adj c S U z w)
      (p : Port c S v w i) : ¬ Deep c S w := by
    intro dw
    obtain ⟨j,q⟩ := a.2.2
    obtain ⟨l,r⟩ := b.2.2
    have dz : ¬Deep c S z := fun e => deepPair sc bad e dw r
    have jz := (stop z).hit dz a.2.1 a.1 q
    exact turn sc bad dw a.1 az r.1.symm p (q.reverse sc) (fun e => k (e.symm ▸ jz))
  exact mem_inter.mpr ⟨mem_union_left _ ((stop v).hit (small b a (p.reverse sc)) wv b.1 p),
    mem_union_left _ ((stop w).hit (small a b p) vw a.1 (p.reverse sc))⟩

omit [DecidableEq C] in
lemma singletonMap (s : X ⊆ S) : MapCap X id S 1 :=
  ⟨fun _ e => s e,fun _ => card_le_one.mpr fun _ m _ n =>
    (mem_filter.mp m).2.trans (mem_filter.mp n).2.symm⟩

set_option maxHeartbeats 900000 in
theorem common (H : Caps c S B b A) (K : Caps c S D b A)
    (tiny : ∀ i ∈ D, mass c S {i} ≤ 2*a) (ap : 0 < a) (tp : 0 < t)
    (ar : A ≤ t*a) (budget : A ≤ a*b)
    (stop : ∀ x, Stop c S x (U x) (f x)) (az : Strong c S z)
    (xs : X ⊆ S) (ys : Y ⊆ S)
    (vx : ∀ v ∈ X, Adj c S U z v) (wy : ∀ w ∈ Y, Adj c S U z w)
    (wide : ∀ w ∈ Y, 10000*b < (nbr c S B w).card)
    (large : ∀ v ∈ X, 4000000*b < (nbr c S D v).card)
    (nx : 1000*t ≤ X.card) (ny : 1000*a ≤ Y.card) (bad : Short c S) : False := by
  classical
  let G := fun x => f x ∪ f z
  have size (x) : (G x).card ≤ 30 := (card_union_le ..).trans
    (Nat.add_le_add (stop x).2.1 (stop z).2.1)
  have ex {L R : Finset V} : Few (L ×ˢ R) (fun e => e.2 ∈ U e.1) (L.card*15) :=
    rows fun i _ => ⟨_,(stop i).1,fun _ _ e => e⟩
  have cost := mutualCost H (singletonMap xs) (singletonMap ys) G size tp (r:=2*a) (by linarith)
  obtain ⟨P,p,hit⟩ := (cost.add (ex (L:=X) (R:=Y))).add (ex (L:=Y) (R:=X)).swap
  have l (v) (hv : v ∈ X) : (Y.filter fun w => (v,w) ∉ P).card ≤ 3*a := by
    obtain ⟨T,_,g⟩ := fan K (xs hv) Subset.rfl (large _ hv)
    apply limited H K g tiny budget ((filter_subset _ _).trans ys)
      (fun w hw => wide _ (mem_filter.mp hw).1) (fun _ _ => .inl le_rfl) le_rfl (size v)
    intro w hw
    obtain ⟨m,e⟩ := mem_filter.mp hw
    have out := fun q => e (hit (v,w) (mem_product.mpr ⟨hv,m⟩) q)
    refine ⟨fun eq => out (.inl (.inl (.inl eq))),G v ∩ G w,inter_subset_left,
      fun q => out (.inl (.inl (.inr (mem_inter.mp q)))),?_⟩
    exact fun _ q => shared H.sym bad stop az (vx _ hv) (wy _ m)
      (fun a => out (.inr a)) (fun a => out (.inl (.inr a))) q
  have e : ((X ×ˢ Y).filter fun e => e ∉ P).card ≤ X.card*(3*a) := by
    simpa only [card_filter,sum_product,sum_const,smul_eq_mul] using sum_le_sum l
  have s : X ×ˢ Y ⊆ P ∪ ((X ×ˢ Y).filter fun e => e ∉ P) := by
    intro i hi
    by_cases a : i ∈ P
    · exact mem_union_left _ a
    exact mem_union_right _ (mem_filter.mpr ⟨hi,a⟩)
  have bnd := (card_le_card s).trans ((card_union_le ..).trans (Nat.add_le_add p e))
  rw [card_product] at bnd
  linarith only [bnd,Nat.mul_le_mul_left X.card ny,Nat.mul_le_mul_right Y.card nx,
    Nat.le_mul_of_pos_right X.card ap,Nat.le_mul_of_pos_right Y.card tp,ny,ap]

end Rainbow.Long
