import Rainbow.Seven
import Rainbow.Paint6
import Rainbow.Separation
open Finset
namespace Rainbow.Long
open Nested Cuts ChainRate
variable {V C : Type*} {Y Z : Finset V} {c : V → V → C}
  {j : C} {p q : V → C} {m k n r : ℕ}
set_option maxHeartbeats 800000 in
lemma obstruction6 [Fintype V] (h : Border c univ Y Z j q p) (hm : 6 ≤ m) :
    ¬ Graph.Copy c (range (2*m+1)) (loose m) := by
  rintro ⟨f,hf,rain⟩
  have mem (a : ℕ) (u : a ≤ 12) : a ∈ range (2*m+1) := mem_range.mpr (by omega)
  have diff {a b d e : ℕ} (aa : a ≤ 12) (bb : b ≤ 12) (dd : d ≤ 12) (ee : e ≤ 12)
      (ab : loose m a b) (de : loose m d e) (ne : (a≠d ∨ b≠e) ∧ (a≠e ∨ b≠d)) :
      c (f a) (f b) ≠ c (f d) (f e) := by
    intro eq
    rcases rain _ (mem _ aa) _ (mem _ bb) ab _ (mem _ dd) _ (mem _ ee) de eq with r|r <;> omega
  have tri (i a b d : ℕ) (hi : i < 6) (ha : 2*i ≤ a ∧ a ≤ 2*i+2)
      (hb : 2*i ≤ b ∧ b ≤ 2*i+2) (hd : 2*i ≤ d ∧ d ≤ 2*i+2)
      (ne : a≠b ∧ a≠d ∧ b≠d) : Blade c univ (f a) (f b,f d) := by
    have ab : loose m a b := ⟨ne.1,i,by omega,ha.1,ha.2,hb⟩
    have ad : loose m a d := ⟨ne.2.1,i,by omega,ha.1,ha.2,hd⟩
    have bd : loose m b d := ⟨ne.2.2,i,by omega,hb.1,hb.2,hd⟩
    refine ⟨mem_univ _,mem_univ _,fun e => ne.1 (hf (mem _ (by omega)) (mem _ (by omega)) e),
      fun e => ne.2.1 (hf (mem _ (by omega)) (mem _ (by omega)) e),
      fun e => ne.2.2 (hf (mem _ (by omega)) (mem _ (by omega)) e),?_,?_,?_⟩
    · exact diff (by omega) (by omega) (by omega) (by omega) ab ad (by omega)
    · exact diff (by omega) (by omega) (by omega) (by omega) ab bd (by omega)
    · exact diff (by omega) (by omega) (by omega) (by omega) ad bd (by omega)
  have joint (i : ℕ) (lo : 1 ≤ i) (hi : i ≤ 5) : f (2*i) ∈ Y := by
    by_contra out
    have left := h.out _ (mem_univ _) out _ _
      (tri (i-1) (2*i) (2*i-2) (2*i-1) (by omega) (by omega) (by omega) (by omega) (by omega))
    have right := h.out _ (mem_univ _) out _ _
      (tri i (2*i) (2*i+1) (2*i+2) (by omega) (by omega) (by omega) (by omega) (by omega))
    have dis (b d : ℕ) (hb : 2*i-2 ≤ b ∧ b < 2*i) (hd : 2*i < d ∧ d ≤ 2*i+2) :
        c (f (2*i)) (f b) ≠ c (f (2*i)) (f d) :=
      diff (by omega) (by omega) (by omega) (by omega)
        ⟨by omega,i-1,by omega,by omega,by omega,by omega,by omega⟩
        ⟨by omega,i,by omega,by omega,by omega,by omega,by omega⟩ (by omega)
    rcases left with l|l <;> rcases right with r|r <;>
      exact dis _ _ (by omega) (by omega) (l.trans r.symm)

  have edge (i : ℕ) (lo : 1 ≤ i) (hi : i ≤ 4) :
      Legal Z j q (f (2*i)) (f (2*(i+1))) (c (f (2*i)) (f (2*(i+1)))) :=
    h.hub _ (joint i lo (by omega)) _ (joint (i+1) (by omega) (by omega)) _
      (tri i (2*i) (2*(i+1)) (2*i+1) (by omega) (by omega) (by omega) (by omega) (by omega))
  have neq (i : ℕ) (lo : 1 ≤ i) (hi : i ≤ 3) :
      c (f (2*i)) (f (2*(i+1))) ≠ c (f (2*(i+1))) (f (2*(i+1+1))) :=
    diff (by omega) (by omega) (by omega) (by omega)
      ⟨by omega,i,by omega,by omega,by omega,by omega,by omega⟩
      ⟨by omega,i+1,by omega,by omega,by omega,by omega,by omega⟩ (by omega)
  have mid (i : ℕ) (lo : 1 ≤ i) (hi : i ≤ 3) : f (2*(i+1)) ∈ Z := by
    by_contra e
    exact neq i lo hi (((edge i lo (by omega)).2.1 e).trans
      ((edge (i+1) (by omega) (by omega)).1 e).symm)
  have a := mid 1 (by decide) (by decide)
  have b := mid 2 (by decide) (by decide)
  have d := mid 3 (by decide) (by decide)
  exact neq 2 (by decide) (by decide) (((edge 2 (by decide) (by decide)).2.2 a b).trans
    ((edge 3 (by decide) (by decide)).2.2 b d).symm)

lemma design6 (hk : 1 ≤ k) (pr : 1 ≤ r) (kr : k ≤ r^7) (rk : r^7 ≤ 128*k)
    (hn : 500*k*r ≤ n) (e : Money k) (he : (∑ i, e i) = edges n) :
    ∃ c : Fin n → Fin n → Fin k, Matches e c ∧
      ∃ Y Z j q p, Border c univ Y Z j q p := by
  let N := 4*k*r
  have vu : r^5 ≤ r^6 := Nat.pow_le_pow_right pr (by decide)
  have uk : r^6 ≤ 128*k := (Nat.pow_le_pow_right pr (show 6 ≤ 7 by decide)).trans rk
  have nk : k ≤ k*r := Nat.le_mul_of_pos_right _ pr
  let x := n-(r^6+6*N)
  have fit : r^6+7*N ≤ n := by unfold N;linarith
  have ex : n = r^6 + (x+N+N+N+N+N+N) := by unfold x; omega
  have nx : N ≤ x := by unfold x;omega
  have sv : r^4 ≤ r^5 := Nat.pow_le_pow_right pr (by decide)
  have cost : toll (r^5) (r^4) ≤ r^9 := by
    unfold toll
    linarith only [twice (r^4),congrArg (r^4*·) (Nat.sub_add_cancel sv),
      Nat.zero_le (r^4),Nat.zero_le (r^8)]
  have pay : k*toll (r^5) (r^4) < ∑ i, e i := by
    have p : 0 < k*r := by positivity
    have m1 : 2*k ≤ n := by linarith
    have big : 500*(k*r) ≤ n := by linarith only [hn]
    have sq := Nat.mul_le_mul big big
    have l : 2*n ≤ n*n := Nat.mul_le_mul_right n (by omega)
    linarith only [he,twice n,l,sq,Nat.mul_le_mul_left k cost,
      Nat.mul_le_mul_left (k*r^2) rk,Nat.mul_pos p p]
  obtain ⟨j,hj⟩ := afford pay
  have fitj : toll (r^5) (r^4) ≤ e j := by omega
  have split : edges n = seed (r^6) (r^5) (r^4)+bill (r^6) (x+N+N+N+N+N+N)+toll (r^5) (r^4) := by
    have hv := cross (r^4) (r^5-r^4)
    rw [Nat.add_sub_of_le sv] at hv
    have hu := cross (r^5) (r^6-r^5)
    rw [Nat.add_sub_of_le vu] at hu
    rw [ex,cross,hu,hv,seed,bill,bill,toll]
    ring
  have pl := schedule6 hk pr kr (N:=N) le_rfl nx (spend e j (toll (r^5) (r^4))) (by have := spent fitj;omega)
  obtain ⟨c,Y,Z,p,q,sc,m,h,_⟩ := paint6 j sv pl (univ : Finset (Fin n)) (by simpa using ex)
  exact ⟨c,⟨sc,fun i => by rw [m,refund fitj]⟩,Y,Z,j,q,p,h⟩

end Rainbow.Long
