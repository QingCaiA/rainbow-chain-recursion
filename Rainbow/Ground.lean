import Rainbow.Border
open Finset
namespace Rainbow.Long
open Nested
variable {V : Type*} [DecidableEq V] {k u v s x t : ℕ}

def Ground (S : Finset V) (v s : ℕ) (j : Fin k) (f : Cuts.Money k) :=
  ∃ (c : V → V → Fin k) (Z D : Finset V) (q : V → Fin k),
    (∀ x y, c x y = c y x) ∧
    (∀ l, mass c S {l} = 2*(f l + if l=j then toll v s else 0)) ∧
    Z ⊆ S ∧ Z.card = v ∧ D ⊆ Z ∧ D.card = s ∧
    (∀ y ∈ S, ∀ z ∈ S, ∀ a, Blade c S y (z,a) → Legal Z j q y z (c y z)) ∧
    (∀ y ∈ D, ∀ z ∈ Z, c y z = j) ∧
    ∀ y ∈ S, y ∉ Z → ∀ z ∈ Z, c y z = q y

lemma ground (j : Fin k) (sv : s ≤ v) {f : Cuts.Money k} (p : Base v s u f)
    (S : Finset V) (hu : S.card = u) : Ground S v s j f := by
  induction p generalizing S with
  | ground pl =>
    obtain ⟨c,Y,q,sc,m,h,cy,pick⟩ := initial j sv pl S hu
    have e : Y = S := eq_of_subset_of_card_le h.sub (by omega)
    subst Y
    obtain ⟨D,d,l,g,_⟩ := pick s sv (.inl le_rfl)
    refine ⟨c,S,D,q,sc,m,Subset.rfl,hu,d,l,?_,g le_rfl,fun _ a b => (b a).elim⟩
    exact fun y hy z hz w b => ⟨fun a => (a hy).elim,fun a => (a hz).elim,fun _ _ => h.hub y hy z hz w b⟩
  | @grow u f p i ih =>
    obtain ⟨w,hw⟩ := card_pos.mp (show 0 < S.card by omega)
    let T := S.erase w
    have ht : T.card = u := by have := card_erase_add_one hw;unfold T;omega
    have fresh : w ∉ T := by simp [T]
    obtain ⟨c,Z,D,q,sc,m,zs,zc,ds,dc,g,fixed,paid⟩ := ih T ht
    have ne {y} (hy : y ∈ T) : y ≠ w := fun e => fresh (e ▸ hy)
    rw [show S = insert w T from (insert_erase hw).symm]
    let l := fun _ : V => i
    let q' := fun y => if y=w then i else q y
    refine ⟨Nested.extend c w l,Z,D,q',esym sc w l,?_,zs.trans (subset_insert ..),zc,ds,dc,?_,?_,?_⟩
    · intro a
      have g := mass_step c fresh (Subset.refl T) i i a
      rw [m,ht] at g
      simp only [ite_self,Nat.sub_self,add_zero] at g
      unfold l
      rw [g]
      dsimp only
      omega
    · intro y hy z hz x b
      rcases mem_insert.mp hy with e|yt
      · subst y
        exact (b.spokes (by simp [Nested.extend,l])).elim
      rcases mem_insert.mp hz with e|zt
      · subst z
        exact (b.first (by simp [Nested.extend,l])).elim
      rcases mem_insert.mp b.right with e|xt
      · change x=w at e
        subst x
        exact (b.second (by simp [Nested.extend,l])).elim
      have h := g y yt z zt x (keep fresh yt zt xt b)
      simpa [Legal,Nested.extend,q',ne yt,ne zt] using h
    · intro y hy z hz
      simp [Nested.extend,ne (zs (ds hy)),ne (zs hz),fixed y hy z hz]
    intro y hy out z hz
    rcases mem_insert.mp hy with rfl|yt
    · simp [Nested.extend,l,q']
    simp [Nested.extend,q',ne yt,ne (zs hz),paid y yt out z hz]

end Rainbow.Long
