import Rainbow.Limit
import Rainbow.SixLow
open Finset Filter
namespace Rainbow.Long
open Nested ChainRate
variable {k n m : ℕ}
noncomputable def seventh (k : ℕ) := (k:ℝ)^((1:ℝ)/7)
noncomputable def eighth (k : ℕ) := (k:ℝ)^((8:ℝ)/7)

lemma seventh_pow (k : ℕ) : seventh k ^ 7 = (k:ℝ) := by
  unfold seventh
  rw [← Real.rpow_mul_natCast (by positivity)]
  norm_num

lemma eighth_eq (k : ℕ) : eighth k = k*seventh k := by
  unfold eighth seventh
  rw [show (8:ℝ)/7=1+1/7 by norm_num, Real.rpow_add_of_nonneg (by positivity)
    (by norm_num) (by norm_num), Real.rpow_one]

lemma seventh_one (hk : 1 ≤ k) : 1 ≤ seventh k :=
  Real.one_le_rpow (by exact_mod_cast hk) (by norm_num)

theorem marked6 (hk : 1 ≤ k) (hn : 1000*eighth k ≤ n) (e : Fin k → ℕ)
    (he : (∑ i, e i) = n.choose 2) :
    ∃ c : Fin n → Fin n → Fin k, Matches e c ∧
      ∃ Y Z j q p, Border c univ Y Z j q p := by
  let r := ⌈seventh k⌉₊
  have one := seventh_one hk
  have ceil : seventh k ≤ r := Nat.le_ceil _
  have pr : 1 ≤ r := by exact_mod_cast one.trans ceil
  have ru : (r:ℝ) ≤ 2*seventh k := by linarith [Nat.ceil_lt_add_one (by linarith : 0 ≤ seventh k)]
  have a : k ≤ r^7 := by
    have l := pow_le_pow_left₀ (by linarith : 0 ≤ seventh k) ceil 7
    rw [seventh_pow] at l
    exact_mod_cast l
  have b : r^7 ≤ 128*k := by
    have l := pow_le_pow_left₀ (Nat.cast_nonneg r) ru 7
    rw [mul_pow,seventh_pow] at l
    norm_num at l
    exact_mod_cast l
  have big : 500*k*r ≤ n := by
    rw [eighth_eq] at hn
    exact_mod_cast (show 500*(k:ℝ)*r ≤ n by
      linarith only [hn,mul_le_mul_of_nonneg_left ru (Nat.cast_nonneg k)])
  exact design6 hk pr a b big e he

theorem universal6 (hk : 1 ≤ k) (hn : 1000*eighth k ≤ n) (e : Fin k → ℕ)
    (he : (∑ i, e i) = n.choose 2) :
    ∃ c : Fin n → Fin n → Fin k, Matches e c ∧
      ∀ m ≥ 6, ¬ Graph.Copy c (range (2*m+1)) (loose m) := by
  obtain ⟨c,p,Y,Z,j,q,g,mk⟩ := marked6 hk hn e he
  exact ⟨c,p,fun _ hm => obstruction6 mk hm⟩

def ExactStart (m k N : ℕ) := IsLeast {n | Graph.Universal (range (2*m+1)) (loose m) k n} N

theorem upper6 (hk : 1 ≤ k) (hm : 6 ≤ m) :
    ∃ N, ExactStart m k N ∧ (N:ℝ) ≤ 1001*eighth k := by
  classical
  have g : Graph.Universal (range (2*m+1)) (loose m) k ⌈1000*eighth k⌉₊ := by
    intro n hn e he
    obtain ⟨c,p,r⟩ := universal6 hk ((Nat.le_ceil _).trans (Nat.cast_le.mpr hn)) e he
    exact ⟨c,p.1,p.2,r _ hm⟩
  have ex : ∃ n, Graph.Universal (range (2*m+1)) (loose m) k n := ⟨_,g⟩
  refine ⟨Nat.find ex,Nat.isLeast_find ex,?_⟩
  have one : 1 ≤ eighth k := by
    rw [eighth_eq]
    exact one_le_mul_of_one_le_of_one_le (by exact_mod_cast hk) (seventh_one hk)
  have h : (Nat.find ex : ℝ) ≤ ↑⌈1000*eighth k⌉₊ := Nat.cast_le.mpr (Nat.find_min' ex g)
  linarith [Nat.ceil_lt_add_one (by linarith : 0 ≤ 1000*eighth k)]

lemma rounding6 (P : ℕ) (pos : 1 ≤ P) :
    ∀ᶠ k : ℕ in atTop, ∃ r : ℕ, 1 ≤ r ∧ P*r^7 ≤ k ∧ 2*k ≤ r^8 ∧
      eighth k ≤ (↑((2*P)^8:ℕ):ℝ)*↑(r^8:ℕ) := by
  let T := 2*(2*P)^7
  filter_upwards [eventually_ge_atTop ((T*P)^7)] with k big
  have pp : 0 < (P:ℝ) := by positivity
  have tp : 1 ≤ T := by unfold T;exact show 0 < 2*(2*P)^7 by positivity
  have fk : 0 ≤ seventh k := by unfold seventh; positivity
  have size : (T:ℝ)*P ≤ seventh k := by
    apply le_of_pow_le_pow_left₀ (by decide : (7:ℕ) ≠ 0) fk
    rw [seventh_pow]
    exact_mod_cast big
  let r := ⌊seventh k / P⌋₊
  have tr : T ≤ r := Nat.le_floor ((le_div_iff₀ pp).mpr size)
  have pr := tp.trans tr
  have l : (r:ℝ)*P ≤ seventh k := (le_div_iff₀ pp).mp (Nat.floor_le (by positivity))
  have u : seventh k ≤ (2*P:ℝ)*r := by
    have a := (div_lt_iff₀ pp).mp (Nat.lt_floor_add_one (seventh k/P))
    change seventh k < ((r:ℝ)+1)*P at a
    linarith only [a,mul_le_mul_of_nonneg_right (show (1:ℝ) ≤ r by exact_mod_cast pr) pp.le]
  have p := pow_le_pow_left₀ (by positivity) l 7
  have q := pow_le_pow_left₀ fk u 7
  rw [seventh_pow,mul_pow] at p q
  have z : k ≤ (2*P)^7*r^7 := by exact_mod_cast q
  refine ⟨r,pr,?_,?_,?_⟩
  · have h : r^7*P^7 ≤ k := by exact_mod_cast p
    have a : P ≤ P^7 := by simpa using Nat.pow_le_pow_right pos (show 1 ≤ 7 by decide)
    rw [mul_comm]
    exact (Nat.mul_le_mul_left _ a).trans h
  · unfold T at tr
    linarith only [z,Nat.mul_le_mul_right (r^7) tr]
  · rw [eighth_eq]
    push_cast
    linarith only [mul_le_mul q u fk (by positivity)]

noncomputable def const6 := (2*factor6)^8

theorem vector6 :
    ∀ᶠ k : ℕ in atTop, ∃ n : ℕ, eighth k / const6 ≤ n ∧
      ∃ e : Fin k → ℕ, (∑ i, e i) = n.choose 2 ∧
        (∃ c : Fin n → Fin n → Fin k, Matches e c) ∧
        ∀ c : Fin n → Fin n → Fin k, Matches e c →
          Graph.Copy c (range (2*6+1)) (loose 6) := by
  have pf : 1 ≤ factor6 := by unfold factor6;omega
  filter_upwards [rounding6 (factor6) pf] with k h
  obtain ⟨r,p,f,n,u⟩ := h
  obtain ⟨e,s,can,force⟩ := force6 p f n
  have pd : 0 < const6 := by unfold const6;positivity
  refine ⟨r^8,(div_le_iff₀ (by positivity : (0:ℝ)<const6)).mpr ?_,e,s,can,?_⟩
  · rw [mul_comm]
    exact u
  exact fun c m => force c m

theorem six_order :
    ∃ L : ℕ, 0 < L ∧ ∀ᶠ k : ℕ in atTop, ∃ N : ℕ,
      IsLeast {n | Graph.Universal (range (2*6+1)) (loose 6) k n} N ∧
      (k:ℝ)^((8:ℝ)/7) / L < N ∧ (N:ℝ) ≤ 1001*(k:ℝ)^((8:ℝ)/7) := by
  have pf : 1 ≤ factor6 := by unfold factor6;omega
  refine ⟨const6,by unfold const6;positivity,?_⟩
  filter_upwards [vector6,eventually_ge_atTop 1] with k v hk
  obtain ⟨n,lo,e,s,_,force⟩ := v
  obtain ⟨N,a,b⟩ := upper6 hk (by decide : 6 ≤ 6)
  have less : n < N := by
    by_contra! z
    obtain ⟨c,h,g,no⟩ := a.1 n z e s
    exact no (force c ⟨h,g⟩)
  exact ⟨N,a,lo.trans_lt (Nat.cast_lt.mpr less),b⟩


end Rainbow.Long
