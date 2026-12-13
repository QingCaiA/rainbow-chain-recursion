import Rainbow.UpperPath
import Rainbow.Forced
import Rainbow.Nine

open Finset Filter
namespace Rainbow.Nested
open ChainRate
variable {k : ℕ}

lemma rounding (P : ℕ) (pos : 1 ≤ P) :
    ∀ᶠ k : ℕ in atTop, ∃ r : ℕ, 1 ≤ r ∧ P*r^5 ≤ k ∧ 2*k ≤ r^6 ∧
      sixth k ≤ (↑((2*P)^6:ℕ):ℝ)*↑(r^6:ℕ) := by
  let T := 2*(2*P)^5
  filter_upwards [eventually_ge_atTop ((T*P)^5)] with k big
  have pp : 0 < (P:ℝ) := by positivity
  have tp : 1 ≤ T := by unfold T;exact show 0 < 2*(2*P)^5 by positivity
  have fk : 0 ≤ fifth k := by unfold fifth; positivity
  have size : (T:ℝ)*P ≤ fifth k := by
    apply le_of_pow_le_pow_left₀ (by decide : (5:ℕ) ≠ 0) fk
    rw [fifth_pow]
    exact_mod_cast big
  let r := ⌊fifth k / P⌋₊
  have tr : T ≤ r := Nat.le_floor ((le_div_iff₀ pp).mpr size)
  have pr := tp.trans tr
  have l : (r:ℝ)*P ≤ fifth k := (le_div_iff₀ pp).mp (Nat.floor_le (by positivity))
  have u : fifth k ≤ (2*P:ℝ)*r := by
    have a := (div_lt_iff₀ pp).mp (Nat.lt_floor_add_one (fifth k/P))
    change fifth k < ((r:ℝ)+1)*P at a
    linarith only [a,mul_le_mul_of_nonneg_right (show (1:ℝ) ≤ r by exact_mod_cast pr) pp.le]
  have p := pow_le_pow_left₀ (by positivity) l 5
  have q := pow_le_pow_left₀ fk u 5
  rw [fifth_pow,mul_pow] at p q
  have z : k ≤ (2*P)^5*r^5 := by exact_mod_cast q
  refine ⟨r,pr,?_,?_,?_⟩
  · have h : r^5*P^5 ≤ k := by exact_mod_cast p
    have a : P ≤ P^5 := by simpa using Nat.pow_le_pow_right pos (show 1 ≤ 5 by decide)
    rw [mul_comm]
    exact (Nat.mul_le_mul_left _ a).trans h
  · unfold T at tr
    linarith only [z,Nat.mul_le_mul_right (r^5) tr]
  · rw [sixth_eq]
    push_cast
    linarith only [mul_le_mul q u fk (by positivity)]

noncomputable def divisor := (2*factor 3)^6

theorem vector :
    ∀ᶠ k : ℕ in atTop, ∃ n : ℕ, sixth k / divisor ≤ n ∧
      ∃ e : Fin k → ℕ, (∑ i, e i) = n.choose 2 ∧
        (∃ c : Fin n → Fin n → Fin k, Matches e c) ∧
        ∀ c : Fin n → Fin n → Fin k, Matches e c →
          Graph.Copy c (range (2*4+1)) (loose 4) := by
  have pf : 1 ≤ factor 3 := by unfold factor;omega
  filter_upwards [rounding (factor 3) pf] with k h
  obtain ⟨r,p,f,n,u⟩ := h
  obtain ⟨e,s,can,force⟩ := forceAt 3 le_rfl p f n
  have pd : 0 < divisor := by unfold divisor;positivity
  refine ⟨r^6,(div_le_iff₀ (by positivity : (0:ℝ)<divisor)).mpr ?_,e,s,can,?_⟩
  · rw [mul_comm]
    exact u
  exact fun c m => embed m.1 (force c m)

theorem four_order :
    ∃ L : ℕ, 0 < L ∧ ∀ᶠ k : ℕ in atTop, ∃ N : ℕ,
      IsLeast {n | Graph.Universal (range (2*4+1)) (loose 4) k n} N ∧
      (k:ℝ)^((6:ℝ)/5) / L < N ∧ (N:ℝ) ≤ 201*(k:ℝ)^((6:ℝ)/5) := by
  have pf : 1 ≤ factor 3 := by unfold factor;omega
  refine ⟨divisor,by unfold divisor;positivity,?_⟩
  filter_upwards [vector,eventually_ge_atTop 1] with k v hk
  obtain ⟨n,lo,e,s,_,force⟩ := v
  obtain ⟨N,a,b⟩ := upper hk (by decide : 4 ≤ 4)
  have less : n < N := by
    by_contra! z
    obtain ⟨c,h,g,no⟩ := a.1 n z e s
    exact no (force c ⟨h,g⟩)
  exact ⟨N,a,lo.trans_lt (Nat.cast_lt.mpr less),b⟩
end Rainbow.Nested
