import Rainbow.Quotas

open Finset
namespace Rainbow.Long

variable {V C : Type*} [DecidableEq V] [DecidableEq C]
  {S T X Y Z : Finset V} {B D F : Finset C} {c : V → V → C}
  {v w y z x : V} {b A d q a t : ℕ}

lemma fund (k n m a b d : ℕ) (ha : a ≤ b) (hb : b ≤ d)
    (hk : 1 ≤ k) (hn : 2*k ≤ n) (hd : d ≤ k) (hm : 6*m ≤ k) :
    ∃ (w : Fin k → ℕ) (B D J : Finset (Fin k)),
      (∑ i, w i) = n.choose 2 ∧ (∀ i, w i ≤ n^2/k+1) ∧
      (∀ i ∈ B, w i = d) ∧ (∀ i ∈ D, w i = b) ∧ (∀ i ∈ J, w i = a) ∧
      B.card = m ∧ D.card = m ∧ J.card = m := by
  obtain ⟨I,_,hI⟩ := exists_subset_card_eq (s := (univ : Finset (Fin k))) (n:=3*m) (by simp;omega)
  obtain ⟨L,li,lc⟩ := exists_subset_card_eq (s:=I) (n:=2*m) (by omega)
  obtain ⟨J,jl,jc⟩ := exists_subset_card_eq (s:=L) (n:=m) (by omega)
  let B := I \ L
  let D := L \ J
  have bc : B.card = m := by unfold B;rw [card_sdiff li];omega
  have dc : D.card = m := by unfold D;rw [card_sdiff jl];omega
  let E := n.choose 2 - (m*d+(m*b+m*a))
  let q := k-3*m
  have hq : 0 < q := by unfold q;omega
  have hqk : k ≤ 2*q := by unfold q;omega
  have hC : Iᶜ.card = q := by rw [card_compl,Fintype.card_fin,hI]
  obtain ⟨S,hS,hcard⟩ := exists_subset_card_eq (s:=Iᶜ) (n:=E%q) (by rw [hC];exact (Nat.mod_lt _ hq).le)
  have pay : 3*m*d ≤ n.choose 2 := by
    rw [Nat.choose_two_right,Nat.le_div_iff_mul_le (by decide : 0 < 2),mul_right_comm]
    exact Nat.mul_le_mul (by omega) (by omega)
  have affordable : m*d+(m*b+m*a) ≤ n.choose 2 := by
    linarith only [pay,Nat.mul_le_mul_left m ha,Nat.mul_le_mul_left m hb]
  have hsmall : d ≤ n^2/k := by
    rw [Nat.le_div_iff_mul_le hk, sq]
    exact Nat.mul_le_mul (by omega) (by omega)
  have hlarge : E/q ≤ n^2/k := by
    rw [Nat.le_div_iff_mul_le hk]
    calc
      _ ≤ (E/q)*(2*q) := Nat.mul_le_mul_left _ hqk
      _ = 2*(q*(E/q)) := by ring
      _ ≤ 2*E := Nat.mul_le_mul_left _ (Nat.mul_div_le _ _)
      _ ≤ 2*(n*(n-1)/2) := by
        rw [← Nat.choose_two_right]
        exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
      _ ≤ n*(n-1) := Nat.mul_div_le _ _
      _ ≤ n^2 := by rw [sq]; exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  let w := fun i => if i ∈ J then a else if i ∈ L then b else if i ∈ I then d
    else E/q + if i ∈ S then 1 else 0
  have j (i) (hi : i ∈ J) : w i = a := by simp [w,hi]
  have t (i) (hi : i ∈ D) : w i = b := by simp [w,(mem_sdiff.mp hi).1,(mem_sdiff.mp hi).2]
  have u (i) (hi : i ∈ B) : w i = d := by
    obtain ⟨h,l⟩ := mem_sdiff.mp hi
    simp [w,h,l,mt (@jl i) l]
  have both : (∑ i ∈ I, w i) = m*d+(m*b+m*a) := by
    rw [← sum_sdiff li,← sum_sdiff jl,sum_const_nat u,sum_const_nat t,sum_const_nat j,bc,dc,jc]
  have hrest : (∑ i ∈ Iᶜ, w i) = E := by
    calc
      _ = ∑ i ∈ Iᶜ, (E/q + if i ∈ S then 1 else 0) := by
        exact sum_congr rfl fun i hi => by
          have ni := mem_compl.mp hi
          simp [w,ni,mt (@li i) ni,mt (@jl i) (mt (@li i) ni)]
      _ = q*(E/q) + E%q := by
        rw [sum_add_distrib, sum_ite_mem, inter_eq_right.mpr hS]
        simp [hC, hcard]
      _ = E := Nat.div_add_mod _ _
  refine ⟨w,B,D,J,?_,?_,u,t,j,bc,dc,jc⟩
  · rw [← sum_add_sum_compl I,both,hrest]
    exact Nat.add_sub_of_le affordable
  intro i
  dsimp [w]
  split_ifs <;> omega

end Rainbow.Long
