import Rainbow.Population

open Finset
namespace Rainbow.Ascend
open Nested Long
variable {V C : Type*} [DecidableEq V] [DecidableEq C]
  {S T X Y Z : Finset V} {B D F P Q : Finset C} {c : V → V → C}
  {v w y z x : V} {b A d a t m n k : ℕ} {i j : C}

variable {E J : Finset C} {r : ℕ}

set_option maxHeartbeats 1600000 in
theorem clash8
    (H : Caps c S B (r^9) (r^11))
    (K : Caps c S D (r^8) (r^11))
    (L : Caps c S E (r^7) (r^11))
    (M : Caps c S J (r^6) (r^11))
    (pr : 16 ≤ r) (sn : S.card ≤ r^10)
    (m0 : mass c S B = 2*(m*r^9))
    (m1 : mass c S D = 2*(m*r^8))
    (m2 : mass c S E = 2*(m*r^7))
    (m3 : mass c S J = 2*(m*r^6))
    (big : 100000000000000000000*r^9 ≤ m) : ¬ Below c S 8 := by
  classical
  intro bad
  have base : 1 ≤ r := by omega
  have pp (i j : ℕ) (l : i ≤ j) : r^i ≤ r^j := Nat.pow_le_pow_right base l
  have b8 := bad.inc (show 8 ≤ 8 by decide)
  choose U f wall using walls H.sym b8
  have many0 := crowded (u:=8) (p:=9) (e:=9) H b8 base sn m0 big
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have many1 := crowded (u:=7) (p:=9) (e:=8) K b8 base sn m1 big
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h1 := increase K (pp 8 9 (by decide))
  have many2 := crowded (u:=6) (p:=9) (e:=8) L b8 base sn m2 big
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h2 := increase L (pp 7 9 (by decide))
  have many3 := crowded (u:=5) (p:=9) (e:=7) M b8 base sn m3 big
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h3 := increase M (pp 6 9 (by decide))
  let col := fun v => ht c S v - 1
  have pal (v) (h : 1 ≤ ht c S v) : col v < 3 := by
    have := (ranks c S v).1
    unfold col
    omega
  have prop : Proper c S U f ∅ (fun _ => True) col := by
    intro v w _ _ av aw l e
    unfold col at e
    have := (l.up H.sym wall (by omega)).1
    omega
  have get {P : Finset C} {u : ℕ} (h : Caps c S P (r^9) (r^11))
      (many : 10000*r^u ≤ (rowsOver c S P (4*r^9)).card) :
      ∃ i < 3, Team c S P (r^9) (r^u) (fun _ => True) col i :=
    selectTeam h (show rowsOver c S P (4*r^9) ⊆ S from filter_subset _ _) (by omega) (by positivity)
      (fun _ hv => ⟨by have := (mem_filter.mp hv).2;omega,trivial⟩) pal le_rfl
  obtain ⟨p0,l0,t0⟩ := get H many0
  obtain ⟨p1,l1,t1⟩ := get h1 many1
  obtain ⟨p2,l2,t2⟩ := get h2 many2
  obtain ⟨p3,l3,t3⟩ := get h3 many3
  have ne01 := different H h1 K.small K.pos (show 0 < r^7 by positivity)
    (by rw [← pow_add];apply pp;decide) (by rw [← pow_add];apply pp;decide)
    (pp _ _ (by decide)) wall (by simp : (∅ : Finset C).card ≤ 40) prop t0 t1
  have ne02 := different H h2 L.small L.pos (show 0 < r^6 by positivity)
    (by rw [← pow_add];apply pp;decide) (by rw [← pow_add];apply pp;decide)
    (pp _ _ (by decide)) wall (by simp : (∅ : Finset C).card ≤ 40) prop t0 t2
  have ne03 := different H h3 M.small M.pos (show 0 < r^5 by positivity)
    (by rw [← pow_add]) (by rw [← pow_add];apply pp;decide)
    (pp _ _ (by decide)) wall (by simp : (∅ : Finset C).card ≤ 40) prop t0 t3
  have ne12 := different h1 h2 L.small L.pos (show 0 < r^6 by positivity)
    (by rw [← pow_add];apply pp;decide) (by rw [← pow_add];apply pp;decide)
    (pp _ _ (by decide)) wall (by simp : (∅ : Finset C).card ≤ 40) prop t1 t2
  have ne13 := different h1 h3 M.small M.pos (show 0 < r^5 by positivity)
    (by rw [← pow_add]) (by rw [← pow_add];apply pp;decide)
    (pp _ _ (by decide)) wall (by simp : (∅ : Finset C).card ≤ 40) prop t1 t3
  have ne23 := different h2 h3 M.small M.pos (show 0 < r^5 by positivity)
    (by rw [← pow_add]) (by rw [← pow_add];apply pp;decide)
    (pp _ _ (by decide)) wall (by simp : (∅ : Finset C).card ≤ 40) prop t2 t3
  omega

end Rainbow.Ascend
