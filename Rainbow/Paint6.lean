import Rainbow.Ground
open Finset
namespace Rainbow.Long
open Nested
variable {V : Type*} [DecidableEq V] {k u v s x t : ℕ}

def Room (S : Finset V) (u v s t : ℕ) (j : Fin k) (f : Cuts.Money k) :=
  ∃ (c : V → V → Fin k) (Y Z : Finset V) (p q : V → Fin k),
    (∀ x y, c x y = c y x) ∧
    (∀ l, mass c S {l} = 2*(f l + if l=j then toll v s else 0)) ∧
    Border c S Y Z j q p ∧ Y.card = u ∧ Z.card = v ∧
    ∀ d ≤ t, d ≤ s ∨ d=v ∨ d=u → ∃ D ⊆ Y, D.card = d ∧ (d ≤ v → D ⊆ Z) ∧
      (∀ y ∈ D, ∀ z ∈ Y, z ∉ D → Legal Z j q y z (c y z)) ∧
      (d ≤ s → ∀ y ∈ D, ∀ z ∈ Y, Legal Z j q y z (c y z)) ∧
      ∀ y ∈ S, y ∉ Y → ∀ z ∈ D, c y z = p y

lemma setup (j : Fin k) (sv : s ≤ v) {f : Cuts.Money k} (pl : Base v s u f)
    (S : Finset V) (hu : S.card = u) : Room S u v s u j f := by
  obtain ⟨c,Z,D,q,sc,m,zs,zc,ds,dc,g,fixed,paid⟩ := ground j sv pl S hu
  have out (y) (hy : y ∈ Z) (z) (hz : z ∈ S) (n : z ∉ Z) : Legal Z j q y z (c y z) :=
    ⟨fun a => (a hy).elim,fun _ => (sc ..).trans (paid z hz n y hy),fun _ h => (n h).elim⟩
  have edge (y) (hy : y ∈ D) (z) (hz : z ∈ S) : Legal Z j q y z (c y z) := by
    by_cases h : z ∈ Z
    · exact ⟨fun a => (a (ds hy)).elim,fun a => (a h).elim,fun _ _ => fixed y hy z h⟩
    exact out y (ds hy) z hz h
  refine ⟨c,S,Z,q,q,sc,m,⟨fun _ a b => (b a).elim,g,Subset.rfl⟩,hu,zc,?_⟩
  intro d _ ok
  by_cases a : d ≤ s
  · obtain ⟨T,ts,l⟩ := exists_subset_card_eq (show d ≤ D.card by omega)
    exact ⟨T,ts.trans (ds.trans zs),l,fun _ => ts.trans ds,fun y hy z hz _ => edge y (ts hy) z hz,
      fun _ y hy => edge y (ts hy),fun _ h n => (n h).elim⟩
  by_cases e : d=v
  · exact ⟨Z,zs,by omega,fun _ => Subset.rfl,out,fun l => (a l).elim,fun _ h n => (n h).elim⟩
  have vu := card_le_card zs
  exact ⟨S,Subset.rfl,by omega,fun l => by omega,fun _ _ _ h n => (n h).elim,
    fun l => (a l).elim,fun _ h n => (n h).elim⟩

set_option maxHeartbeats 750000 in
lemma paint6 (j : Fin k) (sv : s ≤ v) {f : Cuts.Money k} (pl : Steps u v s t x f)
    (S : Finset V) (hu : S.card = u+x) : Room S u v s t j f := by
  induction pl generalizing S with
  | base p => exact setup j sv p S hu
  | @step b d y g _ le ok i a ih =>
    obtain ⟨w,hw⟩ := card_pos.mp (show 0 < S.card by omega)
    let T := S.erase w
    have ht : T.card = u+y := by have := card_erase_add_one hw;unfold T;omega
    have fresh : w ∉ T := by simp [T]
    obtain ⟨c,Y,Z,p,q,sym,m,h,cy,cz,pick⟩ := ih T ht
    obtain ⟨D,dy,cd,dz,sep,fix,all⟩ := pick d le ok
    have mark := stepEdge sym h fresh dy i a all sep
    rw [show S = insert w T from (insert_erase hw).symm]
    refine ⟨_,_,_,_,_,esym sym _ _,?_,mark,cy,cz,?_⟩
    · intro l
      rw [mass_step c fresh (dy.trans h.sub),m,cd,ht]
      dsimp only
      omega
    intro r rd ro
    obtain ⟨E,ey,ce,ez,sf,fx,al⟩ : ∃ E ⊆ D, E.card = r ∧ (r ≤ v → E ⊆ Z) ∧
        (∀ l ∈ E, ∀ z ∈ Y, z ∉ E → Legal Z j q l z (c l z)) ∧
        (r ≤ s → ∀ l ∈ E, ∀ z ∈ Y, Legal Z j q l z (c l z)) ∧
        ∀ l ∈ T, l ∉ Y → ∀ z ∈ E, c l z = p l := by
      by_cases low : d ≤ s
      · obtain ⟨E,ed,ce⟩ := exists_subset_card_eq (show r ≤ D.card by omega)
        exact ⟨E,ed,ce,fun _ => ed.trans (dz (by omega)),fun l hl z hz _ => fix low l (ed hl) z hz,
          fun _ l hl => fix low l (ed hl),fun l hl out z hz => all l hl out z (ed hz)⟩
      obtain ⟨E,ey,ce,ez,sf,fx,al⟩ := pick r (rd.trans le) ro
      refine ⟨E,?_,ce,ez,sf,fx,al⟩
      rcases ok.resolve_left low with e|e
      · rw [eq_of_subset_of_card_le (dz e.le) (by omega)]
        exact ez (by omega)
      rw [eq_of_subset_of_card_le dy (by omega)]
      exact ey
    have ne {l} (hl : l ∈ Y) : l ≠ w := fun e => fresh (e ▸ h.sub hl)
    refine ⟨E,ey.trans dy,ce,ez,?_,?_,?_⟩
    · intro l hl z hz n
      simpa [Nested.extend,ne (dy (ey hl)),ne hz] using sf l hl z hz n
    · intro low l hl z hz
      simpa [Nested.extend,ne (dy (ey hl)),ne hz] using fx low l hl z hz
    intro l hl out z hz
    rcases mem_insert.mp hl with rfl|lt
    · simp [Nested.extend,ey hz]
    simp [Nested.extend,show l ≠ w from fun e => fresh (e ▸ lt),ne (dy (ey hz)),al l lt out z hz]

end Rainbow.Long
