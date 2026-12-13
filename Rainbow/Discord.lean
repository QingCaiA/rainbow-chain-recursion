import Rainbow.Joints
import Rainbow.Collision
open Finset
namespace Rainbow.Nested
open ChainRate
variable {V C : Type*} [DecidableEq V] [DecidableEq C] {c : V → V → C}
  {S Y Z T R : Finset V} {B D F : Finset C} {v w y z : V} {b A a : ℕ}

lemma finishLink (sym : ∀ x y, c x y = c y x)
    (hw : w ∈ S) (rw : w ∈ R) (hv : v ∈ S) (rv : v ∈ R)
    (_vw : v ≠ w) (_vz : v ≠ z) (vy : v ≠ y)
    (p : Blade c S w (y,z)) (fin : FinishAt c (nbr c S D v) v 4 y)
    (d : c v y ≠ c w y) (e : c v y ≠ c w z) (f : c v y ≠ c y z) :
    Link c S R := by
  let F : Finset C := {c w y,c w z,c y z}
  have a : c v y ∉ F := by simp [F,d,e,f]
  have u : ({w,y,z} : Finset V).card ≤ 4 := (three_colours ..).trans (by decide)
  have r : (insert (c v y) F).card ≤ 4 :=
    (card_insert_le _ _).trans (Nat.add_le_add_right (three_colours ..) 1)
  obtain ⟨x,hx,free,cx,dx,diff⟩ := fin _ _ u r
  obtain ⟨xs,vx,_⟩ := mem_nbr.mp hx
  simp only [mem_insert,mem_singleton,not_or] at free
  rw [mem_insert,not_or] at cx dx
  have wy : c y w = c w y := sym _ _
  refine ⟨y,p.left,w,rw,v,rv,z,x,⟨hw,p.right,p.vl.symm,p.lr,p.vr,?_,?_,p.second.symm⟩,
    ⟨hv,xs,vy.symm,Ne.symm free.2.1,vx,?_,?_,diff⟩,?_⟩
  · change c y w ≠ c y z;rw [wy];exact p.first
  · change c y w ≠ c w z;rw [wy];exact p.spokes
  · change c y v ≠ c y x;rw [sym y v];exact Ne.symm cx.1
  · change c y v ≠ c v x;rw [sym y v];exact Ne.symm dx.1
  unfold Avoid
  rw [wy,sym y v,show ({c w y,c y z,c w z} : Finset C) = F by
    ext; simp [F,or_left_comm,or_comm,or_assoc]]
  exact ⟨a,cx.2,dx.2⟩

/-- The fixed-colour rectangle from the three-triangle argument now
produces a pair of triangles whose two remote ends are prescribed. -/
lemma discord (H : Caps c S B b A) (K : Caps c S D b A)
    (bad : ¬ Link c S R) (rv : v ∈ R) (hv : v ∈ S) (hw : w ∈ S) (rw : w ∈ R)
    (vw : v ≠ w) (wide : 16*b < (nbr c S B w).card) (i : C)
    (sub : Y ⊆ nbr c S D v) (fin : ∀ y ∈ Y, FinishAt c (nbr c S D v) v 4 y)
    (fixed : ∀ y ∈ Y, w ≠ y ∧ c w y = i ∧ c v y ≠ i) : Y.card ≤ 8*b := by
  by_contra! large
  let Z := nbr c S B w
  let L := fun y => ({y,v} : Finset V) ∪ nbr c S {c v y} y ∪
    (nbr c S {c v y} w ∪ nbr c S (B ∩ {i}) w)
  let R := fun z => nbr c S {c w z} z
  have ys : Y ⊆ S := fun _ hy => (mem_nbr.mp (sub hy)).1
  have ll (y) (hy : y ∈ Y) : (L y).card ≤ 6*b := by
    have sm := K.small _ (mem_nbr.mp (sub hy)).2.2
    have ic : (nbr c S (B ∩ {i}) w).card ≤ b := by
      by_cases j : i ∈ B
      · rw [inter_eq_right.mpr (singleton_subset_iff.mpr j)]
        exact degree_bound H.sym hw (H.small _ j)
      have emp : B ∩ {i} = ∅ := by
        ext x
        simp
        intro p q
        subst x
        exact j p
      simp [emp,nbr]
    have two : ({y,v} : Finset V).card ≤ 2 :=
      (card_insert_le _ _).trans (by simp)
    apply (card_union_le _ _).trans
    apply (Nat.add_le_add ((card_union_le _ _).trans
      (Nat.add_le_add two (degree_bound H.sym (ys hy) sm))) ((card_union_le _ _).trans
      (Nat.add_le_add (degree_bound H.sym hw sm) ic))).trans
    have := H.pos
    omega
  obtain ⟨y,hy,z,hz,out,back,ci⟩ := cross_find H i Y Z ys (filter_subset _ _) L R
    ll (fun z hz => degree_bound H.sym (mem_nbr.mp hz).1
      (H.small _ (mem_nbr.mp hz).2.2)) large wide
  obtain ⟨wy,eq,ne⟩ := fixed _ hy
  obtain ⟨zs,wz,sm⟩ := mem_nbr.mp hz
  have zne : z ≠ y ∧ z ≠ v := by
    have m : z ∉ ({y,v} : Finset V) := fun e => out (mem_union_left _ (mem_union_left _ e))
    simpa using m
  have yz := zne.1.symm
  have wyz : c w z ≠ c y z := fun e => back
    (mem_nbr.mpr ⟨ys hy,zne.1,mem_singleton.mpr ((H.sym _ _).trans e.symm)⟩)
  have wi : c w z ≠ i := fun e => out (mem_union_right _ (mem_union_right _
    (mem_nbr.mpr ⟨zs,wz,mem_inter.mpr ⟨sm,mem_singleton.mpr e⟩⟩)))
  exact bad (finishLink H.sym hw rw hv rv vw zne.2.symm (mem_nbr.mp (sub hy)).2.1
    ⟨ys hy,zs,wy,wz,yz,by rw [eq]; exact wi.symm,by rw [eq]; exact (ci yz).symm,wyz⟩
    (fin y hy) (by rwa [eq]) (fun e => out (mem_union_right _ (mem_union_left _
      (mem_nbr.mpr ⟨zs,wz,mem_singleton.mpr e.symm⟩))))
    (fun e => out (mem_union_left _ (mem_union_right _
      (mem_nbr.mpr ⟨zs,yz,mem_singleton.mpr e.symm⟩)))))


lemma copyRow (H : Caps c S B b A) (K : Caps c S D b A)
    (bad : ¬ Link c S R) (rv : v ∈ R) (hv : v ∈ S) (hw : w ∈ S) (rw : w ∈ R)
    (vw : v ≠ w) (wide : 16*b < (nbr c S B w).card)
    (len : F.card ≤ 15)
    (hit : ∀ y ∈ S, Blade c S v (w,y) → c v y ∈ F ∨ c w y ∈ F) :
    (nbr c S D v).card ≤ (nbr c S D v ∩ {y ∈ S | w ≠ y ∧ c w y = c v y}).card + 200*b := by
  classical
  let N := nbr c S D v
  let M := N ∩ {y ∈ S | w ≠ y ∧ c w y = c v y}
  let P := insert (c v w) F
  have ps : P.card ≤ 16 := (card_insert_le ..).trans (by omega)
  let U := N.filter fun y => ¬ FinishAt c N v 4 y
  let X := P.biUnion fun i => N.filter fun y => c v y = i
  let L := fun i => N.filter fun y => FinishAt c N v 4 y ∧ w ≠ y ∧ c w y = i ∧ c v y ≠ i
  let Y := P.biUnion L
  have few : U.card ≤ 1+2*(4+4*b+b)+2*4*b :=
    bridge_bad K hv (filter_subset _ _) (fun _ hy => (mem_filter.mp hy).2)
  have nx : X.card ≤ 16*b := by
    refine (card_biUnion_le_card_mul _ _ b ?_).trans (Nat.mul_le_mul_right _ ps)
    intro i _
    by_cases j : i ∈ D
    · apply le_trans _ (degree_bound K.sym hv (K.small _ j))
      apply card_le_card
      intro y hy
      obtain ⟨p,q⟩ := mem_filter.mp hy
      obtain ⟨u,t,_⟩ := mem_nbr.mp p
      exact mem_nbr.mpr ⟨u,t,mem_singleton.mpr q⟩
    have : (N.filter fun y => c v y = i) = ∅ := by
      apply subset_empty.mp
      intro y hy
      obtain ⟨p,q⟩ := mem_filter.mp hy
      exact (j (q ▸ (mem_nbr.mp p).2.2)).elim
    simp [this]
  have ny : Y.card ≤ 16*(8*b) := (card_biUnion_le_card_mul P L (8*b) fun i _ =>
    discord H K bad rv hv hw rw vw wide i (filter_subset _ _)
      (fun _ hy => (mem_filter.mp hy).2.1) (fun _ hy => (mem_filter.mp hy).2.2)).trans
        (Nat.mul_le_mul_right _ ps)
  have sub : N ⊆ M ∪ U ∪ X ∪ Y := by
    intro y hy
    obtain ⟨ys,vy,_⟩ := mem_nbr.mp hy
    by_cases f : FinishAt c N v 4 y
    case neg => exact mem_union_left _ (mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hy,f⟩)))
    by_cases l : c v y ∈ P
    · exact mem_union_left _ (mem_union_right _ (mem_biUnion.mpr ⟨_,l,mem_filter.mpr ⟨hy,rfl⟩⟩))
    have d : c v y ≠ c v w := fun e => l (mem_insert.mpr (.inl e))
    have wy : w ≠ y := fun e => d (congrArg (c v) e.symm)
    by_cases same : c w y = c v y
    · exact mem_union_left _ (mem_union_left _ (mem_union_left _
        (mem_inter.mpr ⟨hy,mem_filter.mpr ⟨ys,wy,same⟩⟩)))
    have col : c w y ∈ P := by
      by_cases g : c v w = c w y
      · exact mem_insert.mpr (.inl g.symm)
      exact mem_insert_of_mem ((hit y ys ⟨hw,ys,vw,vy,wy,d.symm,g,Ne.symm same⟩).resolve_left
        fun k => l (mem_insert_of_mem k))
    exact mem_union_right _ (mem_biUnion.mpr ⟨_,col,mem_filter.mpr ⟨hy,f,wy,rfl,Ne.symm same⟩⟩)
  have cost : N.card ≤ M.card + U.card + X.card + Y.card :=
    (card_le_card sub).trans ((card_union_le _ _).trans
      (Nat.add_le_add_right ((card_union_le _ _).trans
        (Nat.add_le_add_right (card_union_le _ _) _)) _))
  change N.card ≤ M.card + 200*b
  have := H.pos
  omega
end Rainbow.Nested
