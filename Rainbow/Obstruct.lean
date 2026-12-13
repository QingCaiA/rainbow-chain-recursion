import Rainbow.Paint
import Rainbow.Schedule
import Rainbow.Separation

open Finset Filter
namespace Rainbow.Nested
open Cuts ChainRate
variable {V C : Type*} {S Y : Finset V} {c : V → V → C}
  {j : C} {p : V → C} {m k n r : ℕ}

/-- A pair of distinct triangles at the same vertex consumes that
vertex's mark twice unless the vertex belongs to the hub. -/
lemma obstruction [Fintype V] (h : Mark c univ Y j p) (hm : 4 ≤ m) :
    ¬ Graph.Copy c (range (2*m+1)) (loose m) := by
  rintro ⟨f,hf,rain⟩
  have mem (a : ℕ) (u : a ≤ 8) : a ∈ range (2*m+1) := mem_range.mpr (by omega)
  have diff {a b d e : ℕ} (aa : a ≤ 8) (bb : b ≤ 8) (dd : d ≤ 8) (ee : e ≤ 8)
      (ab : loose m a b) (de : loose m d e) (ne : (a≠d ∨ b≠e) ∧ (a≠e ∨ b≠d)) :
      c (f a) (f b) ≠ c (f d) (f e) := by
    intro eq
    rcases rain _ (mem _ aa) _ (mem _ bb) ab _ (mem _ dd) _ (mem _ ee) de eq with r|r <;> omega
  have tri (i a b d : ℕ) (hi : i < 4) (ha : 2*i ≤ a ∧ a ≤ 2*i+2)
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
  have joint (i : ℕ) (lo : 1 ≤ i) (hi : i ≤ 3) : f (2*i) ∈ Y := by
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
  have x := h.hub _ (joint 1 (by decide) (by decide)) _ (joint 2 (by decide) (by decide)) _
    (tri 1 2 4 3 (by decide) (by decide) (by decide) (by decide) (by decide))
  have y := h.hub _ (joint 2 (by decide) (by decide)) _ (joint 3 (by decide) (by decide)) _
    (tri 2 4 6 5 (by decide) (by decide) (by decide) (by decide) (by decide))
  exact diff (a:=2) (b:=4) (d:=4) (e:=6) (by decide) (by decide) (by decide) (by decide)
    ⟨by decide,1,by omega,by decide,by decide,by decide,by decide⟩
    ⟨by decide,2,by omega,by decide,by decide,by decide,by decide⟩ (by decide) (x.trans y.symm)

lemma design (hk : 1 ≤ k) (pr : 1 ≤ r) (kr : k ≤ r^5) (rk : r^5 ≤ 32*k)
    (hn : 100*k*r ≤ n) (e : Money k) (he : (∑ i, e i) = edges n) :
    ∃ c : Fin n → Fin n → Fin k, Matches e c ∧
      ∃ Y j p, Mark c univ Y j p := by
  let N := 4*k*r
  have vu : r^3 ≤ r^4 := Nat.pow_le_pow_right pr (by decide)
  have uk : r^4 ≤ 32*k := (Nat.pow_le_pow_right pr (show 4 ≤ 5 by decide)).trans rk
  have nk : k ≤ k*r := Nat.le_mul_of_pos_right _ pr
  let x := n-(r^4+4*N)
  have fit : r^4+5*N ≤ n := by unfold N;linarith
  have ex : n = r^4 + (x+N+N+N+N) := by unfold x; omega
  have nx : N ≤ x := by unfold x;omega
  have cost : toll (r^4) (r^3) ≤ r^7 := by
    unfold toll
    linarith only [twice (r^3),congrArg (r^3*·) (Nat.sub_add_cancel vu),
      Nat.zero_le (r^3),Nat.zero_le (r^6)]
  have pay : k*toll (r^4) (r^3) < ∑ i, e i := by
    have p : 0 < k*r := by positivity
    have m1 : 2*k ≤ n := by linarith
    have big : 100*(k*r) ≤ n := by linarith only [hn]
    have sq := Nat.mul_le_mul big big
    have l : 2*n ≤ n*n := Nat.mul_le_mul_right n (by omega)
    linarith only [he,twice n,l,sq,Nat.mul_le_mul_left k cost,
      Nat.mul_le_mul_left (k*r^2) rk,Nat.mul_pos p p]
  obtain ⟨j,hj⟩ := afford pay
  have fitj : toll (r^4) (r^3) ≤ e j := by omega
  have split : edges n = Cuts.edges (r^4-r^3)+bill (r^4) (x+N+N+N+N)+toll (r^4) (r^3) := by
    have hu := cross (r^3) (r^4-r^3)
    rw [Nat.add_sub_of_le vu] at hu
    rw [ex,cross,hu,bill,toll]
    ring
  have pl := schedule hk pr kr (N:=N) le_rfl nx (spend e j (toll (r^4) (r^3))) (by have := spent fitj;omega)
  obtain ⟨c,Y,p,sc,m,h,_⟩ := paint j vu pl (univ : Finset (Fin n)) (by simpa using ex)
  exact ⟨c,⟨sc,fun i => by rw [m,refund fitj]⟩,Y,j,p,h⟩
end Rainbow.Nested
