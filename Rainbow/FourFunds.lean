import Rainbow.Quotas

open Finset
namespace Rainbow.Ascend

variable {V C : Type*} [DecidableEq V] [DecidableEq C]
  {S T X Y Z : Finset V} {B D F : Finset C} {c : V → V → C}
  {v w y z x : V} {b A d q a t : ℕ}

lemma fourFunds (k n m a b d h : ℕ) (dh : d ≤ h) (ha : a ≤ b) (hb : b ≤ d)
    (hk : 1 ≤ k) (hn : 2*k ≤ n) (hd : h ≤ k) (hm : 8*m ≤ k) :
    ∃ (w : Fin k → ℕ) (H B D J : Finset (Fin k)),
      (∑ i, w i) = n.choose 2 ∧ (∀ i, w i ≤ n^2/k+1) ∧
      (∀ i ∈ H, w i = h) ∧ (∀ i ∈ B, w i = d) ∧ (∀ i ∈ D, w i = b) ∧ (∀ i ∈ J, w i = a) ∧
      H.card = m ∧ B.card = m ∧ D.card = m ∧ J.card = m := by
  obtain ⟨O,_,hO⟩ := exists_subset_card_eq (s := (univ : Finset (Fin k))) (n:=4*m) (by simp;omega)
  obtain ⟨I,io,hI⟩ := exists_subset_card_eq (s:=O) (n:=3*m) (by omega)
  let H := O \ I
  have hc : H.card = m := by unfold H;rw [card_sdiff io];omega
  obtain ⟨L,li,lc⟩ := exists_subset_card_eq (s:=I) (n:=2*m) (by omega)
  obtain ⟨J,jl,jc⟩ := exists_subset_card_eq (s:=L) (n:=m) (by omega)
  let B := I \ L
  let D := L \ J
  have bc : B.card = m := by unfold B;rw [card_sdiff li];omega
  have dc : D.card = m := by unfold D;rw [card_sdiff jl];omega
  let E := n.choose 2 - (m*h+(m*d+(m*b+m*a)))
  let q := k-4*m
  have hq : 0 < q := by unfold q;omega
  have hqk : k ≤ 2*q := by unfold q;omega
  have hC : Oᶜ.card = q := by rw [card_compl,Fintype.card_fin,hO]
  obtain ⟨S,hS,hcard⟩ := exists_subset_card_eq (s:=Oᶜ) (n:=E%q) (by rw [hC];exact (Nat.mod_lt _ hq).le)
  have pay : 4*m*h ≤ n.choose 2 := by
    rw [Nat.choose_two_right,Nat.le_div_iff_mul_le (by decide : 0 < 2),mul_right_comm]
    exact Nat.mul_le_mul (by omega) (by omega)
  have affordable : m*h+(m*d+(m*b+m*a)) ≤ n.choose 2 := by
    linarith only [pay,Nat.mul_le_mul_left m ha,Nat.mul_le_mul_left m hb,Nat.mul_le_mul_left m dh]
  have hsmall : h ≤ n^2/k := by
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
  let w := fun i => if i ∈ J then a else if i ∈ L then b else if i ∈ I then d else if i ∈ O then h
    else E/q + if i ∈ S then 1 else 0
  have j (i) (hi : i ∈ J) : w i = a := by simp [w,hi]
  have t (i) (hi : i ∈ D) : w i = b := by simp [w,(mem_sdiff.mp hi).1,(mem_sdiff.mp hi).2]
  have u (i) (hi : i ∈ B) : w i = d := by
    obtain ⟨h,l⟩ := mem_sdiff.mp hi
    simp [w,h,l,mt (@jl i) l]
  have eH (i) (hi : i ∈ H) : w i = h := by
    obtain ⟨e,n⟩ := mem_sdiff.mp hi
    have g := mt (@li i) n
    simp [w,e,n,g,mt (@jl i) g]
  have both : (∑ i ∈ O, w i) = m*h+(m*d+(m*b+m*a)) := by
    rw [← sum_sdiff io,← sum_sdiff li,← sum_sdiff jl,sum_const_nat eH,sum_const_nat u,sum_const_nat t,sum_const_nat j,hc,bc,dc,jc]
  have hrest : (∑ i ∈ Oᶜ, w i) = E := by
    calc
      _ = ∑ i ∈ Oᶜ, (E/q + if i ∈ S then 1 else 0) := by
        exact sum_congr rfl fun i hi => by
          have no := mem_compl.mp hi
          have ni := mt (@io i) no
          simp [w,no,ni,mt (@li i) ni,mt (@jl i) (mt (@li i) ni)]
      _ = q*(E/q) + E%q := by
        rw [sum_add_distrib, sum_ite_mem, inter_eq_right.mpr hS]
        simp [hC, hcard]
      _ = E := Nat.div_add_mod _ _
  refine ⟨w,H,B,D,J,?_,?_,eH,u,t,j,hc,bc,dc,jc⟩
  · rw [← sum_add_sum_compl O,both,hrest]
    exact Nat.add_sub_of_le affordable
  intro i
  dsimp [w]
  split_ifs <;> omega

end Rainbow.Ascend
