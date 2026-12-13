import Rainbow.Matched
import Rainbow.Five
open Finset Filter
namespace Rainbow.Long
open Nested ChainRate
variable {V C : Type*} [DecidableEq V] [DecidableEq C] {c : V → V → C}
  {S : Finset V} {B D E : Finset C} {r k m : ℕ}

set_option maxHeartbeats 1100000 in
theorem hierarchy6
    (H : Caps c S B (r^7) (r^9)) (K : Caps c S D (r^6) (r^9))
    (J : Caps c S E (r^5) (r^9))
    (pr : 1 ≤ r) (sn : S.card ≤ r^8)
    (mb : mass c S B = 2*(m*r^7)) (md : mass c S D = 2*(m*r^6))
    (me : mass c S E = 2*(m*r^5)) (big : 10000000000000000000*r^7 ≤ m) :
    ¬ Brief c S := by
  intro bad
  have pp (a b : ℕ) (l : a ≤ b) : r^a ≤ r^b := Nat.pow_le_pow_right pr l
  have h7 : 2000*r^6 ≤ (rowsOver c S B (r^7)).card := by
    apply swarm6 H bad (pp _ _ (by decide)) H.pos
    · apply le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ sn))
      simp only [mul_pow,← pow_mul,← pow_add];apply pp;decide
    · simp only [← pow_add];apply pp;decide
    · refine ⟨r^7,pp _ _ (by decide),by simp only [← pow_mul,← pow_add];apply pp;decide,?_⟩
      apply le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left sn 2))
      simp only [← pow_mul,← pow_add];apply pp;decide
    · linarith only [mb,Nat.mul_le_mul_right (r^7) big,Nat.mul_le_mul_left (2000*r^6) sn,
        show 0<r^14 by positivity]
  obtain ⟨p7,x7⟩ := majority h7
  have h6 : 2000*r^5 ≤ (rowsOver c S D (r^7)).card := by
    apply swarm6 K bad (pp _ _ (by decide)) H.pos
    · apply le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ sn))
      simp only [mul_pow,← pow_mul,← pow_add];apply pp;decide
    · simp only [← pow_add];apply pp;decide
    · refine ⟨r^6,pp _ _ (by decide),by simp only [← pow_mul,← pow_add];apply pp;decide,?_⟩
      apply le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left sn 2))
      simp only [← pow_mul,← pow_add];apply pp;decide
    · linarith only [md,Nat.mul_le_mul_right (r^6) big,Nat.mul_le_mul_left (2000*r^5) sn,
        show 0<r^13 by positivity]
  obtain ⟨p6,x6⟩ := majority h6
  have h5 : 2000*r^4 ≤ (rowsOver c S E (r^7)).card := by
    apply swarm6 J bad (pp _ _ (by decide)) H.pos
    · apply le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ sn))
      simp only [mul_pow,← pow_mul,← pow_add];apply pp;decide
    · simp only [← pow_add];apply pp;decide
    · refine ⟨r^6,pp _ _ (by decide),by simp only [← pow_mul,← pow_add];apply pp;decide,?_⟩
      apply le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left sn 2))
      simp only [← pow_mul,← pow_add];apply pp;decide
    · linarith only [me,Nat.mul_le_mul_right (r^5) big,Nat.mul_le_mul_left (2000*r^4) sn,
        show 0<r^12 by positivity]
  obtain ⟨p5,x5⟩ := majority h5
  have K' : Caps c S D (r^7) (r^9) := ⟨H.sym,H.pos,H.sq,H.all,
    fun i hi => (K.small _ hi).trans (Nat.mul_le_mul_left _ (pp _ _ (by decide)))⟩
  have J' : Caps c S E (r^7) (r^9) := ⟨H.sym,H.pos,H.sq,H.all,
    fun i hi => (J.small _ hi).trans (Nat.mul_le_mul_left _ (pp _ _ (by decide)))⟩
  have ne1 := apart H K' K.small K.pos J.pos
    (by rw [← pow_add];apply pp;decide) (by rw [← pow_add];apply pp;decide) le_rfl x7 x6 bad
  have ne2 := apart H J' J.small J.pos (show 0 < r^4 by positivity)
    (by rw [← pow_add]) (by rw [← pow_add];apply pp;decide) (pp _ _ (by decide)) x7 x5 bad
  have ne3 := apart K' J' J.small J.pos (show 0 < r^4 by positivity)
    (by rw [← pow_add]) (by rw [← pow_add];apply pp;decide) le_rfl x6 x5 bad
  tauto

noncomputable def factor6 : ℕ := 60000000000000000000

theorem force6 (pr : 1 ≤ r) (kr : factor6*r^7 ≤ k) (nk : 2*k ≤ r^8) :
    ∃ e : Fin k → ℕ, (∑ i, e i) = (r^8).choose 2 ∧
      (∃ c : Fin (r^8) → Fin (r^8) → Fin k, Matches e c) ∧
      ∀ c : Fin (r^8) → Fin (r^8) → Fin k, Matches e c →
        Graph.Copy c (range (2*6+1)) (loose 6) := by
  let m := 10000000000000000000*r^7
  unfold factor6 at kr
  have r5 : 2*r^7 ≤ k := by omega
  have rp : 0 < r^7 := by positivity
  have hk : 1 ≤ k := by omega
  have ab : r^5 ≤ r^6 := Nat.pow_le_pow_right pr (by decide)
  have bd : r^6 ≤ r^7 := Nat.pow_le_pow_right pr (by decide)
  obtain ⟨e,B,D,J,sum,cap,p,q,t,bc,dc,jc⟩ := fund k (r^8) m (r^5) (r^6) (r^7)
    ab bd hk nk (by omega) (by unfold m;omega)
  refine ⟨e,sum,any_budget hk e sum,?_⟩
  rintro c ⟨sc,massEq⟩
  have ceiling : (r^8)^2/k+1 ≤ r^9 := by
    exact Nat.succ_le_of_lt ((Nat.div_lt_iff_lt_mul hk).mpr (by
      linarith only [Nat.mul_le_mul_left (r^9) r5,show 0<r^16 by positivity]))
  have all (i) : mass c univ {i} ≤ 2*r^9 :=
    (massEq i).le.trans (Nat.mul_le_mul_left _ ((cap i).trans ceiling))
  have H : Caps c univ B (r^7) (r^9) := ⟨sc,rp,by rw [← pow_mul];exact Nat.pow_le_pow_right pr (by decide),
    all,fun i hi => by rw [massEq,p _ hi]⟩
  have K : Caps c univ D (r^6) (r^9) := ⟨sc,show 0 < r^6 by positivity,by rw [← pow_mul];exact Nat.pow_le_pow_right pr (by decide),
    all,fun i hi => by rw [massEq,q _ hi]⟩
  have tiny (i) (hi : i ∈ J) : mass c univ {i} ≤ 2*r^5 := by rw [massEq,t _ hi]
  have L : Caps c univ J (r^5) (r^9) :=
    ⟨sc,by exact show 0 < r^5 by positivity,by rw [← pow_mul];exact Nat.pow_le_pow_right pr (by decide),all,tiny⟩
  have tot (X : Finset (Fin k)) (a : ℕ) (p : ∀ i ∈ X, e i = a) (l : X.card=m) :
      mass c univ X = 2*(m*a) := by
    rw [mass_sum,← l,← sum_const_nat p,mul_sum]
    exact sum_congr rfl fun i _ => massEq i
  apply Classical.byContradiction
  intro no
  have bad := brief (S:=univ) sc (fun _ _ _ _ g => no (copy sc g le_rfl))
  exact hierarchy6 H K L pr (by simp) (tot _ _ p bc) (tot _ _ q dc) (tot _ _ t jc) le_rfl bad

end Rainbow.Long
