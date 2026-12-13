import Rainbow.Fence

open Finset
namespace Rainbow.Long
open Nested
variable {V C : Type*} [DecidableEq V] [DecidableEq C]
  {S T X Y Z : Finset V} {B D F : Finset C} {c : V → V → C}
  {v w y z x : V} {b A d q a t : ℕ}

lemma bothStops (sc : ∀ u v, c u v = c v u) (bad : Brief c S) (v : V) :
    ∃ (U : Finset V) (F : Finset C), U.card ≤ 15 ∧ F.card ≤ 15 ∧
      ∀ w, Strong c S w → (Deep c S v ↔ Deep c S w) → w ∉ U →
        ∀ i, Port c S v w i → i ∈ F := by
  by_cases h : Deep c S v
  · obtain ⟨U,F,a,b,d,e⟩ := fence sc bad v
    refine ⟨U,F,a,b,?_⟩
    intro w _ s out i p
    by_contra no
    obtain ⟨n,l,g⟩ := p.2 U F (a.trans (by decide)) (b.trans (by decide)) d out no
    rcases l with rfl|rfl
    · exact e (s.mp h) g
    obtain ⟨T,P,t,_,_⟩ := g
    exact bad _ _ _ _ h (s.mp h) t
  obtain ⟨U,F,a⟩ := stops c S v
  exact ⟨U,F,a.1,a.2.1,fun w r _ out _ p => a.hit h out r p⟩

set_option maxHeartbeats 900000 in
theorem matched (H : Caps c S B b A) (K : Caps c S D b A)
    (tiny : ∀ i ∈ D, mass c S {i} ≤ 2*a) (ap : 0 < a) (tp : 0 < t)
    (ar : A ≤ t*a) (budget : A ≤ a*b)
    (xs : X ⊆ S) (ys : Y ⊆ S)
    (same : ∀ v ∈ X, ∀ w ∈ Y, Deep c S v ↔ Deep c S w)
    (wide : ∀ w ∈ Y, 10000*b < (nbr c S B w).card)
    (large : ∀ v ∈ X, 4000000*b < (nbr c S D v).card)
    (nx : 1000*t ≤ X.card) (ny : 1000*a ≤ Y.card) (bad : Brief c S) : False := by
  classical
  choose U G stop using bothStops H.sym bad
  have size (x) : (G x).card ≤ 30 := (stop x).2.1.trans (by decide)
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
    have s := same v hv w m
    have r : Strong c S w := firm H (ys m) (by have := wide w m;omega)
    have l : Strong c S v := firm K (xs hv) (by have := large v hv;omega)
    intro i q
    exact mem_inter.mpr ⟨(stop v).2.2 w r s (fun a => out (.inl (.inr a))) i q,
      (stop w).2.2 v l s.symm (fun a => out (.inr a)) i (q.reverse H.sym)⟩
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


def Band (c : V → V → C) (S : Finset V) (D : Finset C) (b a : ℕ) (p : Prop) :=
  ∃ X ⊆ rowsOver c S D b, 1000*a ≤ X.card ∧ ∀ x ∈ X, Deep c S x ↔ p

lemma majority (h : 2000*a ≤ (rowsOver c S D b).card) : ∃ p, Band c S D b a p := by
  classical
  let X := rowsOver c S D b
  let L := X.filter (Deep c S)
  have l : L ⊆ X := filter_subset _ _
  by_cases big : 1000*a ≤ L.card
  · exact ⟨True,L,l,big,fun x hx => iff_true_intro (mem_filter.mp hx).2⟩
  refine ⟨False,X \ L,sdiff_subset,?_,?_⟩
  · rw [card_sdiff l]
    change 2000*a ≤ X.card at h
    omega
  intro x hx
  exact iff_false_intro (fun p => (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨(mem_sdiff.mp hx).1,p⟩))

lemma apart {p q : Prop} {u : ℕ} (H : Caps c S B b A) (K : Caps c S D b A)
    (tiny : ∀ i ∈ D, mass c S {i} ≤ 2*a) (ap : 0 < a) (tp : 0 < t)
    (ar : A ≤ t*a) (budget : A ≤ a*b) (au : a ≤ u)
    (big : Band c S B b u p) (small : Band c S D b t q) (bad : Brief c S) : ¬ (p ↔ q) := by
  intro e
  obtain ⟨X,xs,l,x⟩ := small
  obtain ⟨Y,ys,f,y⟩ := big
  exact matched H K tiny ap tp ar budget (xs.trans (filter_subset _ _))
    (ys.trans (filter_subset _ _))
    (fun v hv w hw => (x v hv).trans (e.symm.trans (y w hw).symm))
    (fun w hw => by have := (mem_filter.mp (ys hw)).2;omega)
    (fun v hv => by have := (mem_filter.mp (xs hv)).2;omega) l (by omega) bad

end Rainbow.Long
