import Rainbow.Paths
import Rainbow.FourLevels
import Rainbow.Common

open Finset
namespace Rainbow.Ascend
open Nested Long
variable {V C : Type*} [DecidableEq V] [DecidableEq C]
  {S T X Y Z : Finset V} {B D F P Q : Finset C} {c : V → V → C}
  {v w y z x : V} {b A d a t m n k : ℕ} {i j : C}

variable {U : V → Finset V} {f : V → Finset C} {G : V → Prop} {col : V → ℕ}

/- Same rectangle argument as Long.limited with room for the anchor's list. -/
lemma limit80 (H : Caps c S B b A) (K : Caps c S D d A) (g : Fans c S D v Y d)
    (tiny : ∀ i ∈ D, mass c S {i} ≤ 2*a) (budget : A ≤ a*d)
    (sub : T ⊆ S) (wide : ∀ w ∈ T, 10000*b < (nbr c S B w).card)
    (side : ∀ w ∈ T, SparseSide c S Y B w b d) (db : d ≤ b)
    (size : F.card ≤ 80)
    (miss : ∀ w ∈ T, v ≠ w ∧ ∃ P ⊆ F, c v w ∉ P ∧ ∀ i, Port c S v w i → i ∈ P) :
    T.card ≤ 3*a := by
  classical
  have cost : Few (T ×ˢ Y) (fun z => ¬(z.1 ≠ z.2 ∧
      (c z.1 z.2 = c v z.2 ∨ c z.1 z.2 ∈ F))) (T.card*(1000000*d)) :=
    rows fun w hw => by
      obtain ⟨ne,P,p,l,k⟩ := miss w hw
      apply (bottleneck H K g (sub hw) ne (wide _ hw) (side _ hw) db l k).imp
      exact fun _ _ n e => n ⟨e.1,e.2.imp_right (fun u => p u)⟩
  have cp : Few (Y ×ˢ T) (fun z => z.2 ≠ z.1 ∧ c z.2 z.1 = c v z.1) (Y.card*a) := by
    apply rows
    intro y hy
    obtain ⟨ys,_,e⟩ := mem_nbr.mp (g.2.1 hy)
    exact ⟨_,degree_bound H.sym ys (tiny _ e),fun w hw h =>
      mem_nbr.mpr ⟨sub hw,h.1.symm,mem_singleton.mpr ((H.sym ..).trans h.2)⟩⟩
  have fav : Few (T ×ˢ Y) (fun z => z.1 ≠ z.2 ∧ c z.1 z.2 ∈ F) (80*(2*A)) :=
    ⟨_,(mass_bound c S F A (fun i _ => H.all i)).trans (Nat.mul_le_mul_right _ size),
      fun z m e => mem_pairs.mpr ⟨sub (mem_product.mp m).1,
        (mem_nbr.mp (g.2.1 (mem_product.mp m).2)).1,e⟩⟩
  have z := (cost.add (cp.swap.add fav)).bound (by
    rintro ⟨w,y⟩ _
    by_cases k : w ≠ y ∧ (c w y = c v y ∨ c w y ∈ F)
    · exact .inr (k.2.imp (fun e => ⟨k.1,e⟩) (fun e => ⟨k.1,e⟩))
    exact .inl k)
  rw [card_product] at z
  have len := g.2.2.2
  by_contra! big
  linarith only [z,budget,Nat.mul_le_mul_left T.card len.le,
    Nat.mul_lt_mul_of_pos_right big (show 0 < Y.card by omega),Nat.mul_le_mul_left a len.le,
    Nat.zero_le (a*d)]

def Proper (c : V → V → C) (S : Finset V) (U : V → Finset V)
    (f : V → Finset C) (F : Finset C) (G : V → Prop) (col : V → ℕ) :=
  ∀ v w, G v → G w → 1 ≤ ht c S v → 1 ≤ ht c S w →
    Link c S U f F v w → col v ≠ col w

def Team (c : V → V → C) (S : Finset V) (D : Finset C)
    (b t : ℕ) (G : V → Prop) (col : V → ℕ) (p : ℕ) :=
  ∃ X ⊆ S, 1000*t ≤ X.card ∧
    ∀ x ∈ X, 4000000*b < (nbr c S D x).card ∧ G x ∧ col x=p

lemma selectTeam (H : Caps c S D b A)
    (sub : T ⊆ S) (big : 4000*t ≤ T.card) (tp : 0 < t)
    (wide : ∀ v ∈ T, 4000000*b < (nbr c S D v).card ∧ G v)
    (rangeCol : ∀ v, 1 ≤ ht c S v → col v < n) (small : n ≤ 3) :
    ∃ p < n, Team c S D b t G col p := by
  classical
  let X := fun p => T.filter fun v => col v=p
  by_contra! no
  have cover : T ⊆ (range n).biUnion X := by
    intro v hv
    have s := firm H (sub hv) (by have := (wide v hv).1;omega)
    exact mem_biUnion.mpr ⟨col v,mem_range.mpr (rangeCol _ ((ranks c S v).2.1.mpr s)),
      mem_filter.mpr ⟨hv,rfl⟩⟩
  have few : T.card ≤ n*(1000*t) := by
    apply (card_le_card cover).trans
    conv_rhs => arg 1;rw [← card_range n]
    apply card_biUnion_le_card_mul
    intro p hp
    by_contra! many
    exact no p (mem_range.mp hp) ⟨X p,(filter_subset _ _).trans sub,many.le,fun v hv =>
      ⟨(wide v (mem_filter.mp hv).1).1,(wide v (mem_filter.mp hv).1).2,(mem_filter.mp hv).2⟩⟩
  have := few.trans (Nat.mul_le_mul_right _ small)
  omega

set_option maxHeartbeats 1100000 in
theorem different {p q u : ℕ} (H : Caps c S B b A) (K : Caps c S D b A)
    (tiny : ∀ i ∈ D, mass c S {i} ≤ 2*a) (ap : 0 < a) (tp : 0 < t)
    (ar : A ≤ t*a) (budget : A ≤ a*b) (au : a ≤ u)
    (wall : ∀ v, Wall c S v (U v) (f v)) (sf : F.card ≤ 40)
    (prop : Proper c S U f F G col)
    (big : Team c S B b u G col p) (small : Team c S D b t G col q) : p ≠ q := by
  classical
  intro eq
  obtain ⟨X,xs,nx,xg⟩ := small
  obtain ⟨Y,ys,yc,yg⟩ := big
  have ny : 1000*a ≤ Y.card := by omega
  have wide (w) (hw : w ∈ Y) : 10000*b < (nbr c S B w).card := by
    have := (yg _ hw).1
    omega
  have large (v) (hv : v ∈ X) := (xg v hv).1
  let G' := fun x => f x ∪ F
  have size (x) : (G' x).card ≤ 80 := (card_union_le ..).trans (Nat.add_le_add (wall x).2.1 sf)
  have ex {L R : Finset V} : Few (L ×ˢ R) (fun e => e.2 ∈ U e.1) (L.card*40) :=
    rows fun i _ => ⟨_,(wall i).1,fun _ _ e => e⟩
  have cost := mutualCost H (singletonMap xs) (singletonMap ys) G' size tp (r:=2*a) (by linarith)
  obtain ⟨P,p,hit⟩ := (cost.add (ex (L:=X) (R:=Y))).add (ex (L:=Y) (R:=X)).swap
  have l (v) (hv : v ∈ X) : (Y.filter fun w => (v,w) ∉ P).card ≤ 3*a := by
    obtain ⟨T,_,g⟩ := fan K (xs hv) Subset.rfl (large _ hv)
    apply limit80 H K g tiny budget ((filter_subset _ _).trans ys)
      (fun w hw => wide _ (mem_filter.mp hw).1) (fun _ _ => .inl le_rfl) le_rfl (size v)
    intro w hw
    obtain ⟨m,e⟩ := mem_filter.mp hw
    have out := fun q => e (hit (v,w) (mem_product.mpr ⟨hv,m⟩) q)
    refine ⟨fun eq => out (.inl (.inl (.inl eq))),G' v ∩ G' w,inter_subset_left,
      fun q => out (.inl (.inl (.inr (mem_inter.mp q)))),?_⟩
    have r : 1 ≤ ht c S w := (ranks c S w).2.1.mpr (firm H (ys m) (by have := wide w m;omega))
    have l : 1 ≤ ht c S v := (ranks c S v).2.1.mpr (firm K (xs hv) (by have := large v hv;omega))
    intro i port
    by_contra fail
    have a1 : i ∉ F := fun z => fail (mem_inter.mpr ⟨mem_union_right _ z,mem_union_right _ z⟩)
    have a2 : i ∉ f v ∨ i ∉ f w := by
      by_contra! z
      exact fail (mem_inter.mpr ⟨mem_union_left _ z.1,mem_union_left _ z.2⟩)
    exact prop v w (xg v hv).2.1 (yg w m).2.1 l r
      ⟨fun a => out (.inr a),fun a => out (.inl (.inr a)),i,port,a1,a2⟩
      ((xg v hv).2.2.trans (eq.symm.trans (yg w m).2.2.symm))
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


end Rainbow.Ascend
