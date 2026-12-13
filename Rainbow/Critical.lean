import Rainbow.Recursive
import Rainbow.Witnesses
import Rainbow.Orders
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

open Finset Filter
namespace Rainbow.Ascend
open Nested Long ChainRate
variable {k : ℕ}

noncomputable def ninth (k : ℕ) := (k:ℝ)^((1:ℝ)/9)
noncomputable def tenth (k : ℕ) := (k:ℝ)^((10:ℝ)/9)

lemma ninth_pow (k : ℕ) : ninth k ^ 9 = (k:ℝ) := by
  unfold ninth
  rw [← Real.rpow_mul_natCast (by positivity)]
  norm_num

lemma tenth_eq (k : ℕ) : tenth k = k*ninth k := by
  unfold tenth ninth
  rw [show (10:ℝ)/9=1+1/9 by norm_num, Real.rpow_add_of_nonneg (by positivity)
    (by norm_num) (by norm_num), Real.rpow_one]

lemma rounding8 (P : ℕ) (pos : 1 ≤ P) :
    ∀ᶠ k : ℕ in atTop, ∃ r : ℕ, 1 ≤ r ∧ P*r^9 ≤ k ∧ 2*k ≤ r^10 ∧
      tenth k ≤ (↑((2*P)^10:ℕ):ℝ)*↑(r^10:ℕ) := by
  let T := 2*(2*P)^9
  filter_upwards [eventually_ge_atTop ((T*P)^9)] with k big
  have pp : 0 < (P:ℝ) := by positivity
  have tp : 1 ≤ T := by unfold T;exact show 0 < 2*(2*P)^9 by positivity
  have fk : 0 ≤ ninth k := by unfold ninth; positivity
  have size : (T:ℝ)*P ≤ ninth k := by
    apply le_of_pow_le_pow_left₀ (by decide : (9:ℕ) ≠ 0) fk
    rw [ninth_pow]
    exact_mod_cast big
  let r := ⌊ninth k / P⌋₊
  have tr : T ≤ r := Nat.le_floor ((le_div_iff₀ pp).mpr size)
  have pr := tp.trans tr
  have l : (r:ℝ)*P ≤ ninth k := (le_div_iff₀ pp).mp (Nat.floor_le (by positivity))
  have u : ninth k ≤ (2*P:ℝ)*r := by
    have a := (div_lt_iff₀ pp).mp (Nat.lt_floor_add_one (ninth k/P))
    change ninth k < ((r:ℝ)+1)*P at a
    linarith only [a,mul_le_mul_of_nonneg_right (show (1:ℝ) ≤ r by exact_mod_cast pr) pp.le]
  have p := pow_le_pow_left₀ (by positivity) l 9
  have q := pow_le_pow_left₀ fk u 9
  rw [ninth_pow,mul_pow] at p q
  have z : k ≤ (2*P)^9*r^9 := by exact_mod_cast q
  refine ⟨r,pr,?_,?_,?_⟩
  · have h : r^9*P^9 ≤ k := by exact_mod_cast p
    have a : P ≤ P^9 := by simpa using Nat.pow_le_pow_right pos (show 1 ≤ 9 by decide)
    rw [mul_comm]
    exact (Nat.mul_le_mul_left _ a).trans h
  · unfold T at tr
    linarith only [z,Nat.mul_le_mul_right (r^9) tr]
  · rw [tenth_eq]
    push_cast
    linarith only [mul_le_mul q u fk (by positivity)]

noncomputable def loss7 := (2*factor)^8

theorem vector7 :
    ∀ᶠ k : ℕ in atTop, ∃ n : ℕ, eighth k / loss7 ≤ n ∧
      ∃ e : Fin k → ℕ, (∑ i, e i) = n.choose 2 ∧
        (∃ c : Fin n → Fin n → Fin k, Matches e c) ∧
        ∀ c : Fin n → Fin n → Fin k, Matches e c →
          Graph.Copy c (range (2*7+1)) (loose 7) := by
  have pf : 1 ≤ factor := by unfold factor;omega
  filter_upwards [rounding6 (factor) pf] with k h
  obtain ⟨r,p,f,n,u⟩ := h
  obtain ⟨e,s,can,force⟩ := force7 p f n
  have pd : 0 < loss7 := by unfold loss7;positivity
  refine ⟨r^8,(div_le_iff₀ (by positivity : (0:ℝ)<loss7)).mpr ?_,e,s,can,?_⟩
  · rw [mul_comm]
    exact u
  exact fun c m => force c m

theorem seven_order :
    ∃ L : ℕ, 0 < L ∧ ∀ᶠ k : ℕ in atTop, ∃ N : ℕ,
      IsLeast {n | Graph.Universal (range (2*7+1)) (loose 7) k n} N ∧
      (k:ℝ)^((8:ℝ)/7) / L < N ∧ (N:ℝ) ≤ 59*(k:ℝ)^((8:ℝ)/7) := by
  have pf : 1 ≤ factor := by unfold factor;omega
  refine ⟨loss7,by unfold loss7;positivity,?_⟩
  filter_upwards [vector7,eventually_ge_atTop 1] with k v hk
  obtain ⟨n,lo,e,s,_,force⟩ := v
  obtain ⟨N,a,b⟩ := Cascade.upper (by decide : 2 ≤ 3) (by decide : 2*3 ≤ 7) hk
  norm_num at b
  have less : n < N := by
    by_contra! z
    obtain ⟨c,h,g,no⟩ := a.1 n z e s
    exact no (force c ⟨h,g⟩)
  exact ⟨N,a,lo.trans_lt (Nat.cast_lt.mpr less),b⟩


noncomputable def loss8 := (2*factor)^10

theorem vector8 :
    ∀ᶠ k : ℕ in atTop, ∃ n : ℕ, tenth k / loss8 ≤ n ∧
      ∃ e : Fin k → ℕ, (∑ i, e i) = n.choose 2 ∧
        (∃ c : Fin n → Fin n → Fin k, Matches e c) ∧
        ∀ c : Fin n → Fin n → Fin k, Matches e c →
          Graph.Copy c (range (2*8+1)) (loose 8) := by
  have pf : 1 ≤ factor := by unfold factor;omega
  filter_upwards [rounding8 (factor) pf] with k h
  obtain ⟨r,p,f,n,u⟩ := h
  obtain ⟨e,s,can,force⟩ := force8 p f n
  have pd : 0 < loss8 := by unfold loss8;positivity
  refine ⟨r^10,(div_le_iff₀ (by positivity : (0:ℝ)<loss8)).mpr ?_,e,s,can,?_⟩
  · rw [mul_comm]
    exact u
  exact fun c m => force c m

theorem eight_order :
    ∃ L : ℕ, 0 < L ∧ ∀ᶠ k : ℕ in atTop, ∃ N : ℕ,
      IsLeast {n | Graph.Universal (range (2*8+1)) (loose 8) k n} N ∧
      (k:ℝ)^((10:ℝ)/9) / L < N ∧ (N:ℝ) ≤ 75*(k:ℝ)^((10:ℝ)/9) := by
  have pf : 1 ≤ factor := by unfold factor;omega
  refine ⟨loss8,by unfold loss8;positivity,?_⟩
  filter_upwards [vector8,eventually_ge_atTop 1] with k v hk
  obtain ⟨n,lo,e,s,_,force⟩ := v
  obtain ⟨N,a,b⟩ := Cascade.eight hk (by decide : 8 ≤ 8)
  have less : n < N := by
    by_contra! z
    obtain ⟨c,h,g,no⟩ := a.1 n z e s
    exact no (force c ⟨h,g⟩)
  exact ⟨N,a,lo.trans_lt (Nat.cast_lt.mpr less),b⟩


lemma slower {a b : ℝ} (ab : a < b) (M : ℝ) :
    ∀ᶠ k : ℕ in atTop, M*(k:ℝ)^a < (k:ℝ)^b := by
  have g : Tendsto (fun k : ℕ => (k:ℝ)^(b-a)) atTop atTop :=
    (tendsto_rpow_atTop (sub_pos.mpr ab)).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 1,g.eventually (eventually_gt_atTop M)] with k p m
  have l := mul_lt_mul_of_pos_right m (show 0 < (k:ℝ)^a by positivity)
  rwa [← Real.rpow_add (by positivity : (0:ℝ) < k),sub_add_cancel] at l


theorem drops (M : ℝ) (hm : 0 ≤ M) :
    ∀ᶠ k : ℕ in atTop, ∃ A B, Nested.ExactStart 7 k A ∧ Nested.ExactStart 8 k B ∧
      M*k < (B:ℝ) ∧ M*B < (A:ℝ) ∧
      (∀ m ≥ 8, ∃ N, Nested.ExactStart m k N ∧ M*N < (A:ℝ)) ∧
      ∀ m ≥ 10, ∃ N, Nested.ExactStart m k N ∧ M*N < (B:ℝ) := by
  obtain ⟨D,p,seven⟩ := seven_order
  obtain ⟨E,q,eight⟩ := eight_order
  filter_upwards [seven,eight,eventually_ge_atTop 1,
    slower (show (1:ℝ) < 10/9 by norm_num) (M*E),
    slower (show (10:ℝ)/9 < 8/7 by norm_num) (M*75*D),
    slower (show (12:ℝ)/11 < 10/9 by norm_num) (M*91*E)] with k a b hk e l g
  obtain ⟨A,x,lo,_⟩ := a
  obtain ⟨B,y,le,hi⟩ := b
  rw [Real.rpow_one] at e
  have first : M*(75*(k:ℝ)^((10:ℝ)/9)) < (A:ℝ) := by
    apply lt_trans _ lo
    rw [lt_div_iff₀ (by positivity : (0:ℝ)<D)]
    linarith only [l]
  refine ⟨A,B,x,y,lt_trans ?_ le,(mul_le_mul_of_nonneg_left hi hm).trans_lt first,?_,?_⟩
  · rw [lt_div_iff₀ (by positivity : (0:ℝ)<E)];linarith only [e]
  · intro m h
    obtain ⟨N,j,u⟩ := Cascade.eight hk h
    exact ⟨N,j,(mul_le_mul_of_nonneg_left u hm).trans_lt first⟩
  intro m h
  obtain ⟨N,j,u⟩ := Cascade.ten hk h
  refine ⟨N,j,(mul_le_mul_of_nonneg_left u hm).trans_lt (lt_trans ?_ le)⟩
  rw [lt_div_iff₀ (by positivity : (0:ℝ)<E)]
  linarith only [g]

end Rainbow.Ascend
