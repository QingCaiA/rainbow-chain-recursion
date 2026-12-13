import Rainbow.Clash7
import Rainbow.Clash8
import Rainbow.FourFunds
import Rainbow.Labels

open Finset Filter
namespace Rainbow.Ascend
open Nested Long ChainRate
variable {r k : ℕ}

noncomputable def factor : ℕ := 800000000000000000000

theorem force7 (pr : 1 ≤ r) (kr : factor*r^7 ≤ k) (nk : 2*k ≤ r^8) :
    ∃ e : Fin k → ℕ, (∑ i, e i) = (r^8).choose 2 ∧
      (∃ c : Fin (r^8) → Fin (r^8) → Fin k, Matches e c) ∧
      ∀ c : Fin (r^8) → Fin (r^8) → Fin k, Matches e c →
        Graph.Copy c (range (2*7+1)) (loose 7) := by
  let m := 100000000000000000000*r^7
  unfold factor at kr
  have r5 : 2*r^7 ≤ k := by omega
  have rp : 0 < r^7 := by positivity
  have hk : 1 ≤ k := by omega
  have pp (a b : ℕ) (l : a ≤ b) : r^a ≤ r^b := Nat.pow_le_pow_right pr l
  have large : 16 ≤ r := by
    apply Nat.le_of_mul_le_mul_right _ rp
    rw [pow_succ r 7,mul_comm (r^7)] at nk
    omega
  obtain ⟨e,B,D,E,J,sum,cap,p,q,t,u,bc,dc,ec,jc⟩ := fourFunds k (r^8) m
    (r^4) (r^5) (r^6) (r^7) (pp _ _ (by decide)) (pp _ _ (by decide))
    (pp _ _ (by decide)) hk nk (by omega) (by unfold m;omega)
  refine ⟨e,sum,any_budget hk e sum,?_⟩
  rintro c ⟨sc,massEq⟩
  have ceiling : (r^8)^2/k+1 ≤ r^9 := by
    exact Nat.succ_le_of_lt ((Nat.div_lt_iff_lt_mul hk).mpr (by
      linarith only [Nat.mul_le_mul_left (r^9) r5,show 0<r^16 by positivity]))
  have all (i) : mass c univ {i} ≤ 2*r^9 :=
    (massEq i).le.trans (Nat.mul_le_mul_left _ ((cap i).trans ceiling))
  have H : Caps c univ B (r^7) (r^9) :=
    ⟨sc,by exact show 0 < r^7 by positivity,by rw [← pow_mul];exact pp _ _ (by decide),
      all,fun i hi => by rw [massEq,p _ hi]⟩
  have K : Caps c univ D (r^6) (r^9) :=
    ⟨sc,by exact show 0 < r^6 by positivity,by rw [← pow_mul];exact pp _ _ (by decide),
      all,fun i hi => by rw [massEq,q _ hi]⟩
  have L : Caps c univ E (r^5) (r^9) :=
    ⟨sc,by exact show 0 < r^5 by positivity,by rw [← pow_mul];exact pp _ _ (by decide),
      all,fun i hi => by rw [massEq,t _ hi]⟩
  have M : Caps c univ J (r^5) (r^9) :=
    ⟨sc,by exact show 0 < r^5 by positivity,by rw [← pow_mul];exact pp _ _ (by decide),
      all,fun i hi => by rw [massEq,u _ hi];exact Nat.mul_le_mul_left _ (pp _ _ (by decide))⟩
  have tot (X : Finset (Fin k)) (a : ℕ) (p : ∀ i ∈ X, e i = a) (l : X.card=m) :
      mass c univ X = 2*(m*a) := by
    rw [mass_sum,← l,← sum_const_nat p,mul_sum]
    exact sum_congr rfl fun i _ => massEq i
  apply Classical.byContradiction
  intro no
  have bad : Below c univ 7 := fun _ h _ _ _ _ g => no (Long.copy sc g h)
  exact clash7 H K L M (fun i hi => by rw [massEq,u _ hi]) large (by simp)
    (tot _ _ p bc) (tot _ _ q dc) (tot _ _ t ec) (tot _ _ u jc) le_rfl bad

theorem force8 (pr : 1 ≤ r) (kr : factor*r^9 ≤ k) (nk : 2*k ≤ r^10) :
    ∃ e : Fin k → ℕ, (∑ i, e i) = (r^10).choose 2 ∧
      (∃ c : Fin (r^10) → Fin (r^10) → Fin k, Matches e c) ∧
      ∀ c : Fin (r^10) → Fin (r^10) → Fin k, Matches e c →
        Graph.Copy c (range (2*8+1)) (loose 8) := by
  let m := 100000000000000000000*r^9
  unfold factor at kr
  have r5 : 2*r^9 ≤ k := by omega
  have rp : 0 < r^9 := by positivity
  have hk : 1 ≤ k := by omega
  have pp (a b : ℕ) (l : a ≤ b) : r^a ≤ r^b := Nat.pow_le_pow_right pr l
  have large : 16 ≤ r := by
    apply Nat.le_of_mul_le_mul_right _ rp
    rw [pow_succ r 9,mul_comm (r^9)] at nk
    omega
  obtain ⟨e,B,D,E,J,sum,cap,p,q,t,u,bc,dc,ec,jc⟩ := fourFunds k (r^10) m
    (r^6) (r^7) (r^8) (r^9) (pp _ _ (by decide)) (pp _ _ (by decide))
    (pp _ _ (by decide)) hk nk (by omega) (by unfold m;omega)
  refine ⟨e,sum,any_budget hk e sum,?_⟩
  rintro c ⟨sc,massEq⟩
  have ceiling : (r^10)^2/k+1 ≤ r^11 := by
    exact Nat.succ_le_of_lt ((Nat.div_lt_iff_lt_mul hk).mpr (by
      linarith only [Nat.mul_le_mul_left (r^11) r5,show 0<r^20 by positivity]))
  have all (i) : mass c univ {i} ≤ 2*r^11 :=
    (massEq i).le.trans (Nat.mul_le_mul_left _ ((cap i).trans ceiling))
  have H : Caps c univ B (r^9) (r^11) :=
    ⟨sc,by exact show 0 < r^9 by positivity,by rw [← pow_mul];exact pp _ _ (by decide),
      all,fun i hi => by rw [massEq,p _ hi]⟩
  have K : Caps c univ D (r^8) (r^11) :=
    ⟨sc,by exact show 0 < r^8 by positivity,by rw [← pow_mul];exact pp _ _ (by decide),
      all,fun i hi => by rw [massEq,q _ hi]⟩
  have L : Caps c univ E (r^7) (r^11) :=
    ⟨sc,by exact show 0 < r^7 by positivity,by rw [← pow_mul];exact pp _ _ (by decide),
      all,fun i hi => by rw [massEq,t _ hi]⟩
  have M : Caps c univ J (r^6) (r^11) :=
    ⟨sc,by exact show 0 < r^6 by positivity,by rw [← pow_mul];exact pp _ _ (by decide),
      all,fun i hi => by rw [massEq,u _ hi]⟩
  have tot (X : Finset (Fin k)) (a : ℕ) (p : ∀ i ∈ X, e i = a) (l : X.card=m) :
      mass c univ X = 2*(m*a) := by
    rw [mass_sum,← l,← sum_const_nat p,mul_sum]
    exact sum_congr rfl fun i _ => massEq i
  apply Classical.byContradiction
  intro no
  have bad : Below c univ 8 := fun _ h _ _ _ _ g => no (Long.copy sc g h)
  exact clash8 H K L M large (by simp)
    (tot _ _ p bc) (tot _ _ q dc) (tot _ _ t ec) (tot _ _ u jc) le_rfl bad

end Rainbow.Ascend
