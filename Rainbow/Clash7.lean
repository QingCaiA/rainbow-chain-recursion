import Rainbow.Population

open Finset
namespace Rainbow.Ascend
open Nested Long
variable {V C : Type*} [DecidableEq V] [DecidableEq C]
  {S T X Y Z : Finset V} {B D F P Q : Finset C} {c : V → V → C}
  {v w y z x : V} {b A d a t m n k : ℕ} {i j : C}

variable {E J : Finset C} {r : ℕ}

set_option maxHeartbeats 1600000 in
theorem clash7
    (H : Caps c S B (r^7) (r^9))
    (K : Caps c S D (r^6) (r^9))
    (L : Caps c S E (r^5) (r^9))
    (M : Caps c S J (r^5) (r^9))
    (tiny : ∀ i ∈ J, mass c S {i} ≤ 2*r^4)
    (pr : 16 ≤ r) (sn : S.card ≤ r^8)
    (m0 : mass c S B = 2*(m*r^7))
    (m1 : mass c S D = 2*(m*r^6))
    (m2 : mass c S E = 2*(m*r^5))
    (m3 : mass c S J = 2*(m*r^4))
    (big : 100000000000000000000*r^7 ≤ m) : ¬ Below c S 7 := by
  classical
  intro bad
  have base : 1 ≤ r := by omega
  have pp (i j : ℕ) (l : i ≤ j) : r^i ≤ r^j := Nat.pow_le_pow_right base l
  have b8 := bad.inc (show 7 ≤ 8 by decide)
  choose U f wall using walls H.sym b8
  have many0 := crowded (u:=6) (p:=7) (e:=7) H b8 base sn m0 big
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have many1 := crowded (u:=5) (p:=7) (e:=6) K b8 base sn m1 big
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h1 := increase K (pp 6 7 (by decide))
  have many2 := crowded (u:=4) (p:=7) (e:=6) L b8 base sn m2 big
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h2 := increase L (pp 5 7 (by decide))
  let T := rowsOver c S B (r^7) ∪ rowsOver c S D (r^7) ∪ rowsOver c S E (r^7)
  have ts : T ⊆ S := union_subset (union_subset (filter_subset _ _) (filter_subset _ _))
    (filter_subset _ _)
  have tc : T.card*10000 ≤ m := sparseUnion L H K base m2 m0 m1
  obtain ⟨z,Y,g,lo⟩ := anchor (b:=r^6) (t:=r^4) M b8 tiny (by positivity)
    (by apply le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ sn))
        simp only [mul_pow,← pow_mul,← pow_add];apply pp;decide)
    (by simp only [← pow_add];apply pp;decide) (pp _ _ (by decide)) (room pr sn) ts (by
      linarith only [m3,Nat.mul_le_mul_right (r^4) big,Nat.mul_le_mul_right (r^4) tc,
        show 0<r^11 by positivity])
  have az := (ranks c S z).2.1.mpr (firm M g.1
    (by have := g.2.2.2;have := card_le_card g.2.1;omega))
  let col := fun v => if Hot c S U f z v then 1 else (0:ℕ)
  have pal (v) (_ : 1 ≤ ht c S v) : col v < 2 := by unfold col;split <;> decide
  have prop : Proper c S U f (f z) (Near c S U z) col := by
    intro v w nv nw av aw l e
    apply incompatible H.sym bad wall az av aw nv nw l
    unfold col at e
    by_cases a : Hot c S U f z v <;> by_cases b : Hot c S U f z w <;>
      simp [a,b] at e ⊢
  have side (P : Finset C) (sub : rowsOver c S P (r^7) ⊆ T)
      (w) (hw : w ∈ rowsOver c S P (4*r^7)) :
      SparseSide c S Y P w (r^7) (r^5) := by
    right
    intro y hy
    have small : (nbr c S P y).card ≤ 10000000*r^7 := le_of_not_gt fun e =>
      lo y hy (sub (mem_filter.mpr ⟨(mem_nbr.mp (g.2.1 hy)).1,e⟩))
    have := (mem_filter.mp hw).2
    omega
  obtain ⟨p0,l0,t0⟩ := nearTeam H M g tiny wall many0
    (side B (subset_union_left.trans subset_union_left)) base (by decide) pal
  obtain ⟨p1,l1,t1⟩ := nearTeam h1 M g tiny wall many1
    (side D (subset_union_right.trans subset_union_left)) base (by decide) pal
  obtain ⟨p2,l2,t2⟩ := nearTeam h2 M g tiny wall many2
    (side E (subset_union_right)) base (by decide) pal
  have ne01 := different H h1 K.small K.pos (show 0 < r^5 by positivity)
    (by rw [← pow_add];apply pp;decide) (by rw [← pow_add];apply pp;decide)
    (pp _ _ (by decide)) wall (wall z).2.1 prop t0 t1
  have ne02 := different H h2 L.small L.pos (show 0 < r^4 by positivity)
    (by rw [← pow_add]) (by rw [← pow_add];apply pp;decide)
    (pp _ _ (by decide)) wall (wall z).2.1 prop t0 t2
  have ne12 := different h1 h2 L.small L.pos (show 0 < r^4 by positivity)
    (by rw [← pow_add]) (by rw [← pow_add];apply pp;decide)
    (pp _ _ (by decide)) wall (wall z).2.1 prop t1 t2
  omega

end Rainbow.Ascend
