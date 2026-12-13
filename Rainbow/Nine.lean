import Rainbow.Joints
import Rainbow.Separation
open Finset
namespace Rainbow.Nested
open ChainRate
variable {V C : Type*} [DecidableEq C] {c : V → V → C} {S : Finset V}

noncomputable def line : Finset (Fin 9 × Fin 9) :=
  {(6,7),(6,8),(7,8),(2,0),(2,1),(0,1),(4,6),(4,5),(6,5),(4,2),(4,3),(2,3)}

def Four (x y : Fin 9) := x ≠ y ∧ ∃ i : Fin 4,
  2*i.val ≤ x.val ∧ x.val ≤ 2*i.val+2 ∧ 2*i.val ≤ y.val ∧ y.val ≤ 2*i.val+2

noncomputable instance : DecidableRel Four := fun x y => by unfold Four;infer_instance

set_option maxRecDepth 4000 in
lemma cert : Graph.Covers Four univ line ∧ Graph.Oriented line := by
  unfold Graph.Covers Graph.Oriented
  decide

omit [DecidableEq C] in
lemma transfer (p : Graph.Copy c univ Four) :
    Graph.Copy c (range (2*4+1)) (loose 4) := by
  obtain ⟨f,inj,edge⟩ := p
  let u : ℕ → Fin 9 := fun x => ⟨x%9,Nat.mod_lt _ (by decide)⟩
  have bi (a) (p : a ∈ range (2*4+1)) : (u a).val = a := Nat.mod_eq_of_lt (mem_range.mp p)
  have adj (a) (ha : a ∈ range (2*4+1)) (b) (hb : b ∈ range (2*4+1))
      (ab : loose 4 a b) : Four (u a) (u b) := by
    obtain ⟨ne,j,hj,q⟩ := ab
    have := bi a ha
    have := bi b hb
    exact ⟨by omega,⟨j,hj⟩,by simpa only [bi a ha,bi b hb] using q⟩
  have ui : Set.InjOn u ↑(range (2*4+1)) := by
    intro a ha b hb e
    exact (bi a ha).symm.trans ((congrArg Fin.val e).trans (bi b hb))
  refine ⟨f ∘ u,fun _ ha _ hb d => ui ha hb (inj (mem_univ _) (mem_univ _) d),?_⟩
  intro a ha b hb ab x hx y hy xy d
  exact (edge _ (mem_univ _) _ (mem_univ _) (adj a ha b hb ab) _ (mem_univ _)
    _ (mem_univ _) (adj x hx y hy xy) d).imp
    (fun e => ⟨ui ha hx e.1,ui hb hy e.2⟩) (fun e => ⟨ui ha hy e.1,ui hb hx e.2⟩)

private lemma prepend {I J : Type*} [DecidableEq I] {a : I} {T : Finset I} {f : I → J}
    (h : ∀ b ∈ T, f a ≠ f b) (p : Set.InjOn f ↑T) : Set.InjOn f ↑(insert a T) := by
  intro x hx y hy e
  rcases mem_insert.mp hx with rfl|u <;> rcases mem_insert.mp hy with rfl|w
  · rfl
  · exact (h _ w e).elim
  · exact (h _ u e.symm).elim
  · exact p u w e

set_option maxHeartbeats 1600000 in
theorem place (l : Link c S (roots c S)) :
    Placed c S univ line := by
  obtain ⟨y,ys,v,rv,w,rw,z,x,b,d,avoid⟩ := l
  let D : Finset C := {c v y,c v z,c v w,c v x,c y w,c y x,c w x,c y v,c y z,c v z}
  have small : D.card ≤ 15 := by
    unfold D
    repeat' (apply (card_insert_le _ _).trans; apply Nat.succ_le_succ)
    simp
  obtain ⟨a,t,m,ma⟩ := (root_mem.mp rv).2 D small
  let G : Finset C := {c w y,c w z,c w v,c w x,c w a,c w t,
    c v a,c v t,c a t,c y w,c y x,c w x,c y v,c y z,c v z}
  have gs : G.card ≤ 15 := by
    unfold G
    repeat' (apply (card_insert_le _ _).trans; apply Nat.succ_le_succ)
    simp
  obtain ⟨s,u,n,na⟩ := (root_mem.mp rw).2 G gs
  simp only [Avoid,D,G,mem_insert,mem_singleton,not_or] at ma na avoid
  have vw : v ≠ w := fun e => avoid.1.1 (congrArg (c y) e.symm)
  have vx : v ≠ x := fun e => avoid.2.1.1 (congrArg (c y) e.symm)
  have wz : w ≠ z := fun e => avoid.1.2.1 (congrArg (c y) e)
  have xz : x ≠ z := fun e => avoid.2.1.2.1 (congrArg (c y) e)
  let f : Fin 9 → V := fun i => if i=0 then a else if i=1 then t else if i=2 then v
    else if i=3 then z else if i=4 then y else if i=5 then x else if i=6 then w
    else if i=7 then s else u
  refine ⟨f,?_,?_,?_⟩
  · intro i _
    unfold f
    split_ifs
    · exact m.left
    · exact m.right
    · exact b.left
    · exact b.right
    · exact ys
    · exact d.right
    · exact d.left
    · exact n.left
    · exact n.right
  · rw [show (univ : Finset (Fin 9)) = {7,8,0,1,6,5,4,2,3} by decide]
    have l1 : a ≠ w ∧ a ≠ x ∧ a ≠ y ∧ a ≠ v ∧ a ≠ z := by
      exact ⟨fun e => ma.1.2.2.1 (congrArg (c v) e),fun e => ma.1.2.2.2.1 (congrArg (c v) e),
        fun e => ma.1.1 (congrArg (c v) e),m.vl.symm,fun e => ma.1.2.1 (congrArg (c v) e)⟩
    have l2 : t ≠ w ∧ t ≠ x ∧ t ≠ y ∧ t ≠ v ∧ t ≠ z := by
      exact ⟨fun e => ma.2.1.2.2.1 (congrArg (c v) e),fun e => ma.2.1.2.2.2.1 (congrArg (c v) e),
        fun e => ma.2.1.1 (congrArg (c v) e),m.vr.symm,fun e => ma.2.1.2.1 (congrArg (c v) e)⟩
    apply prepend
    · simp only [forall_mem_insert,mem_singleton,forall_eq]
      have l := na.1
      exact ⟨n.lr,fun e => l.2.2.2.2.1 (congrArg (c w) e),fun e => l.2.2.2.2.2.1 (congrArg (c w) e),
        n.vl.symm,fun e => l.2.2.2.1 (congrArg (c w) e),fun e => l.1 (congrArg (c w) e),
        fun e => l.2.2.1 (congrArg (c w) e),fun e => l.2.1 (congrArg (c w) e)⟩
    apply prepend
    · simp only [forall_mem_insert,mem_singleton,forall_eq]
      have l := na.2.1
      exact ⟨fun e => l.2.2.2.2.1 (congrArg (c w) e),fun e => l.2.2.2.2.2.1 (congrArg (c w) e),
        n.vr.symm,fun e => l.2.2.2.1 (congrArg (c w) e),fun e => l.1 (congrArg (c w) e),
        fun e => l.2.2.1 (congrArg (c w) e),fun e => l.2.1 (congrArg (c w) e)⟩
    apply prepend
    · simp only [forall_mem_insert,mem_singleton,forall_eq];exact ⟨m.lr,l1⟩
    apply prepend
    · simp only [forall_mem_insert,mem_singleton,forall_eq];exact l2
    apply prepend
    · simp only [forall_mem_insert,mem_singleton,forall_eq];exact ⟨d.lr,d.vl.symm,vw.symm,wz⟩
    apply prepend
    · simp only [forall_mem_insert,mem_singleton,forall_eq];exact ⟨d.vr.symm,vx.symm,xz⟩
    apply prepend
    · simp only [forall_mem_insert,mem_singleton,forall_eq];exact ⟨b.vl,b.vr⟩
    apply prepend
    · simp only [mem_singleton,forall_eq];exact b.lr
    rw [coe_singleton];exact Set.injOn_singleton ..
  unfold line
  apply prepend
  · simp only [forall_mem_insert,mem_singleton,forall_eq]
    exact ⟨n.spokes,n.first,na.1.2.2.2.2.2.2⟩
  apply prepend
  · simp only [forall_mem_insert,mem_singleton,forall_eq]
    exact ⟨n.second,na.2.1.2.2.2.2.2.2⟩
  apply prepend
  · simp only [forall_mem_insert,mem_singleton,forall_eq];exact na.2.2.2.2.2.2.2.2
  apply prepend
  · simp only [forall_mem_insert,mem_singleton,forall_eq];exact ⟨m.spokes,m.first,ma.1.2.2.2.2⟩
  apply prepend
  · simp only [forall_mem_insert,mem_singleton,forall_eq];exact ⟨m.second,ma.2.1.2.2.2.2⟩
  apply prepend
  · simp only [forall_mem_insert,mem_singleton,forall_eq];exact ma.2.2.2.2.2.2
  apply prepend
  · simp only [forall_mem_insert,mem_singleton,forall_eq];exact ⟨d.spokes,d.first,avoid.1⟩
  apply prepend
  · simp only [forall_mem_insert,mem_singleton,forall_eq];exact ⟨d.second,avoid.2.1⟩
  apply prepend
  · simp only [forall_mem_insert,mem_singleton,forall_eq];exact avoid.2.2
  apply prepend
  · simp only [forall_mem_insert,mem_singleton,forall_eq];exact ⟨b.spokes,b.first⟩
  apply prepend
  · simp only [mem_singleton,forall_eq];exact b.second
  rw [coe_singleton];exact Set.injOn_singleton ..
theorem embed (sc : ∀ x y, c x y = c y x) (l : Link c S (roots c S)) :
    Graph.Copy c (range (2*4+1)) (loose 4) := by
  obtain ⟨f,_,u,v⟩ := place l
  exact transfer ((Graph.copy_iff cert.1 cert.2 sc).mpr ⟨f,u,v⟩)
end Rainbow.Nested
