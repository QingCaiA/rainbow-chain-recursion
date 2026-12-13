import Rainbow.Tiles

open Finset
namespace Rainbow.Long
open Nested
variable {V C : Type*} [DecidableEq V] [DecidableEq C]
  {S T X Y Z : Finset V} {B D F : Finset C} {c : V → V → C}
  {v w y z x : V} {b A d q a t : ℕ}

variable {i : C}

def SparseSide (c : V → V → C) (S Y : Finset V) (B : Finset C) (w : V) (b d : ℕ) :=
  b ≤ d ∨ ∀ y ∈ Y, 4*(nbr c S B y).card ≤ (nbr c S B w).card

lemma SparseSide.cut (h : SparseSide c S Y B w b d) (s : T ⊆ Y) :
    SparseSide c S T B w b d :=
  h.imp_right fun f _ m => f _ (s m)

lemma reflected (H : Caps c S B b A) (ys : Y ⊆ S) (p : SparseSide c S Y B w b d)
    (large : 10000*d < Y.card) :
    Few (Y ×ˢ nbr c S B w) (fun a => a.1 ≠ a.2 ∧ c a.1 a.2 = c w a.2)
      ((Y.card*(nbr c S B w).card)/4) := by
  let Z := nbr c S B w
  rcases p with l|s
  · have e : Few (Z ×ˢ Y) (fun a => a.2 ≠ a.1 ∧ c a.2 a.1 = c w a.1) (Z.card*b) := by
      apply rows
      intro z hz
      obtain ⟨zs,_,col⟩ := mem_nbr.mp hz
      refine ⟨_,degree_bound H.sym zs (H.small _ col),?_⟩
      exact fun y hy a => mem_nbr.mpr ⟨ys hy,a.1.symm,mem_singleton.mpr ((H.sym ..).trans a.2)⟩
    apply e.swap.weaken
    apply (Nat.le_div_iff_mul_le (by decide : 0<4)).mpr
    change Z.card*b*4 ≤ Y.card*Z.card
    linarith only [Nat.mul_le_mul_left Z.card (by omega : 4*b ≤ Y.card)]
  have e : Few (Y ×ˢ Z) (fun a => a.1 ≠ a.2 ∧ c a.1 a.2 = c w a.2) (Y.card*(Z.card/4)) := by
    apply rows
    intro y hy
    refine ⟨nbr c S B y,(Nat.le_div_iff_mul_le (by decide : 0<4)).mpr (by rw [mul_comm];exact s y hy),?_⟩
    exact fun z hz a => mem_nbr.mpr ⟨(mem_nbr.mp hz).1,a.1,by rw [a.2];exact (mem_nbr.mp hz).2.2⟩
  apply e.weaken
  rw [Nat.le_div_iff_mul_le (by decide : 0<4),mul_assoc]
  exact Nat.mul_le_mul_left _ (Nat.div_mul_le_self ..)

set_option maxHeartbeats 850000 in
lemma window (H : Caps c S B b A) (K : Caps c S D d A)
    (hv : v ∈ S) (hw : w ∈ S) (vw : v ≠ w)
    (wide : 10000*b < (nbr c S B w).card)
    (sub : Y ⊆ nbr c S D v) (fin : ∀ y ∈ Y, FinishAt c (nbr c S D v) v 60 y)
    (fixed : ∀ y ∈ Y, w ≠ y ∧ c w y = i ∧ c v y ≠ i)
    (side : SparseSide c S Y B w b d) (db : d ≤ b)
    (large : 10000*d < Y.card) : Port c S v w i := by
  classical
  refine ⟨vw,?_⟩
  intro U F u f v0 w0 i0
  let Z := nbr c S B w
  have ys : Y ⊆ S := fun _ m => (mem_nbr.mp (sub m)).1
  have zs : Z ⊆ S := filter_subset _ _
  have ref := reflected H ys side large
  have dp := K.pos
  have bp := H.pos
  change 10000*b < Z.card at wide
  have lc : Few (Y ×ˢ Z) (fun p => p.2 ∈ U ∨ p.2 = p.1 ∨ p.2 = v ∨
      c w p.2 ∈ insert i (insert (c v p.1) F) ∨
      (p.1 ≠ p.2 ∧ c p.1 p.2 = c v p.1)) (Y.card*(110*b)) := by
    apply rows
    intro y hy
    have a : Few Z (fun z => z ∈ U) U.card := ⟨U,le_rfl,fun _ _ e => e⟩
    have l : Few Z (fun z => z=y) 1 := ⟨{y},by simp,fun _ _ => mem_singleton.mpr⟩
    have k : Few Z (fun z => z=v) 1 := ⟨{v},by simp,fun _ _ => mem_singleton.mpr⟩
    have m := shade H hw (Subset.refl Z) (insert i (insert (c v y) F))
    have r : Few Z (fun z => y ≠ z ∧ c y z = c v y) d :=
      ⟨_,degree_bound K.sym (ys hy) (K.small _ (mem_nbr.mp (sub hy)).2.2),
       fun z hz e => mem_nbr.mpr ⟨zs hz,e.1,mem_singleton.mpr e.2⟩⟩
    have len : (insert i (insert (c v y) F)).card ≤ 52 :=
      (card_insert_le ..).trans (by have := card_insert_le (c v y) F;omega)
    exact (a.add (l.add (k.add (m.add r)))).weaken (by have := Nat.mul_le_mul_right b len;omega)
  have rc : Few (Z ×ˢ Y) (fun p => p.2 ∈ U ∨ c v p.2 ∈ F) (Z.card*(100*d)) := by
    apply rows
    intro _ _
    have a : Few Y (fun y => y ∈ U) U.card := ⟨U,le_rfl,fun _ _ e => e⟩
    exact (a.add (shade K hv sub F)).weaken (by have := Nat.mul_le_mul_right d f;omega)
  have cc : Few (Y ×ˢ Z) (fun p => p.1 ≠ p.2 ∧ c p.1 p.2 ∈ insert i F) (51*(2*A)) :=
    ⟨_,(mass_bound c S (insert i F) A (fun j _ => H.all j)).trans
      (Nat.mul_le_mul_right _ ((card_insert_le ..).trans (by omega))),
      fun p m e => mem_pairs.mpr ⟨ys (mem_product.mp m).1,zs (mem_product.mp m).2,e⟩⟩
  refine ⟨2,.inr rfl,?_⟩
  by_contra fail
  have z := (((lc.add rc.swap).add cc).add ref).bound (by
    rintro ⟨y,z⟩ m
    obtain ⟨hy,hz⟩ := mem_product.mp m
    by_contra bad
    simp only [not_or,mem_insert] at bad
    obtain ⟨⟨⟨⟨zu,zy,zv,⟨wi,wy',wf⟩,yzv⟩,yu,yf⟩,yzf⟩,rep⟩ := bad
    have yz := Ne.symm zy
    obtain ⟨wy,eq,ne⟩ := fixed _ hy
    have diff : c y z ≠ i := fun e => yzf ⟨yz,.inl e⟩
    have h : c w z ≠ c y z := fun e => rep ⟨yz,e.symm⟩
    exact fail (twoSteps H.sym hv hw (sub hy) (fin _ hy) vw u f v0 w0 yu zu
      ⟨ys hy,zs hz,wy,(mem_nbr.mp hz).2.1,yz,by rw [eq];exact Ne.symm wi,by rw [eq];exact diff.symm,h⟩
      ⟨by rwa [eq],wf,fun e => yzf ⟨yz,.inr e⟩⟩ (Ne.symm zv) yf (by rwa [eq]) (Ne.symm wy')
      (fun e => yzv ⟨yz,e.symm⟩)))
  rw [card_product] at z
  change Y.card*Z.card ≤ _ + (Y.card*Z.card)/4 at z
  have z1 := Nat.mul_le_mul_left Y.card wide.le
  have z2 := Nat.mul_le_mul_right Z.card large.le
  have z3 := Nat.mul_le_mul large.le wide.le
  linarith only [z,z1,z2,z3,Nat.div_mul_le_self (Y.card*Z.card) 4,K.sq,
    Nat.mul_le_mul_left d db,Nat.mul_pos dp dp]

end Rainbow.Long
