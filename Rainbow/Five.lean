import Rainbow.Hierarchy
import Rainbow.Labels
import Rainbow.Fund
import Rainbow.OrderFour
open Finset Filter
namespace Rainbow.Long
open Nested ChainRate
variable {r k : ℕ}

noncomputable def factor5 : ℕ := 60000000000000000000

theorem force5 (pr : 1 ≤ r) (kr : factor5*r^5 ≤ k) (nk : 2*k ≤ r^6) :
    ∃ e : Fin k → ℕ, (∑ i, e i) = (r^6).choose 2 ∧
      (∃ c : Fin (r^6) → Fin (r^6) → Fin k, Matches e c) ∧
      ∀ c : Fin (r^6) → Fin (r^6) → Fin k, Matches e c →
        Graph.Copy c (range (2*5+1)) (loose 5) := by
  let m := 10000000000000000000*r^5
  unfold factor5 at kr
  have r5 : 2*r^5 ≤ k := by omega
  have rp : 0 < r^5 := by positivity
  have hk : 1 ≤ k := by omega
  have ab : r^3 ≤ r^4 := Nat.pow_le_pow_right pr (by decide)
  have bd : r^4 ≤ r^5 := Nat.pow_le_pow_right pr (by decide)
  obtain ⟨e,B,D,J,sum,cap,p,q,t,bc,dc,jc⟩ := fund k (r^6) m (r^3) (r^4) (r^5)
    ab bd hk nk (by omega) (by unfold m;omega)
  refine ⟨e,sum,any_budget hk e sum,?_⟩
  rintro c ⟨sc,massEq⟩
  have ceiling : (r^6)^2/k+1 ≤ r^7 := by
    exact Nat.succ_le_of_lt ((Nat.div_lt_iff_lt_mul hk).mpr (by
      linarith only [Nat.mul_le_mul_left (r^7) r5,show 0<r^12 by positivity]))
  have all (i) : mass c univ {i} ≤ 2*r^7 :=
    (massEq i).le.trans (Nat.mul_le_mul_left _ ((cap i).trans ceiling))
  have H : Caps c univ B (r^5) (r^7) := ⟨sc,rp,by rw [← pow_mul];exact Nat.pow_le_pow_right pr (by decide),
    all,fun i hi => by rw [massEq,p _ hi]⟩
  have K : Caps c univ D (r^4) (r^7) := ⟨sc,show 0 < r^4 by positivity,by rw [← pow_mul];exact Nat.pow_le_pow_right pr (by decide),
    all,fun i hi => by rw [massEq,q _ hi]⟩
  have tiny (i) (hi : i ∈ J) : mass c univ {i} ≤ 2*r^3 := by rw [massEq,t _ hi]
  have L : Caps c univ J (r^4) (r^7) :=
    ⟨sc,K.pos,K.sq,all,fun i hi => (tiny i hi).trans (Nat.mul_le_mul_left _ ab)⟩
  have tot (X : Finset (Fin k)) (a : ℕ) (p : ∀ i ∈ X, e i = a) (l : X.card=m) :
      mass c univ X = 2*(m*a) := by
    rw [mass_sum,← l,← sum_const_nat p,mul_sum]
    exact sum_congr rfl fun i _ => massEq i
  apply Classical.byContradiction
  intro no
  exact hierarchy H K L tiny pr (by simp) (tot _ _ p bc) (tot _ _ q dc) (tot _ _ t jc)
    le_rfl (fun _ h _ _ _ _ g => no (copy sc g h))
noncomputable def const5 := (2*factor5)^6

theorem vector5 :
    ∀ᶠ k : ℕ in atTop, ∃ n : ℕ, sixth k / const5 ≤ n ∧
      ∃ e : Fin k → ℕ, (∑ i, e i) = n.choose 2 ∧
        (∃ c : Fin n → Fin n → Fin k, Matches e c) ∧
        ∀ c : Fin n → Fin n → Fin k, Matches e c →
          Graph.Copy c (range (2*5+1)) (loose 5) := by
  have pf : 1 ≤ factor5 := by unfold factor5;omega
  filter_upwards [rounding (factor5) pf] with k h
  obtain ⟨r,p,f,n,u⟩ := h
  obtain ⟨e,s,can,force⟩ := force5 p f n
  have pd : 0 < const5 := by unfold const5;positivity
  refine ⟨r^6,(div_le_iff₀ (by positivity : (0:ℝ)<const5)).mpr ?_,e,s,can,?_⟩
  · rw [mul_comm]
    exact u
  exact fun c m => force c m

theorem five_order :
    ∃ L : ℕ, 0 < L ∧ ∀ᶠ k : ℕ in atTop, ∃ N : ℕ,
      IsLeast {n | Graph.Universal (range (2*5+1)) (loose 5) k n} N ∧
      (k:ℝ)^((6:ℝ)/5) / L < N ∧ (N:ℝ) ≤ 201*(k:ℝ)^((6:ℝ)/5) := by
  have pf : 1 ≤ factor5 := by unfold factor5;omega
  refine ⟨const5,by unfold const5;positivity,?_⟩
  filter_upwards [vector5,eventually_ge_atTop 1] with k v hk
  obtain ⟨n,lo,e,s,_,force⟩ := v
  obtain ⟨N,a,b⟩ := Nested.upper hk (by decide : 4 ≤ 5)
  have less : n < N := by
    by_contra! z
    obtain ⟨c,h,g,no⟩ := a.1 n z e s
    exact no (force c ⟨h,g⟩)
  exact ⟨N,a,lo.trans_lt (Nat.cast_lt.mpr less),b⟩

end Rainbow.Long
