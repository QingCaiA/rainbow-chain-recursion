import Rainbow.Obstruct

open Finset Filter
namespace Rainbow.Nested
open ChainRate
variable {k n m : ℕ}
noncomputable def fifth (k : ℕ) := (k:ℝ)^((1:ℝ)/5)
noncomputable def sixth (k : ℕ) := (k:ℝ)^((6:ℝ)/5)

lemma fifth_pow (k : ℕ) : fifth k ^ 5 = (k:ℝ) := by
  unfold fifth
  rw [← Real.rpow_mul_natCast (by positivity)]
  norm_num

lemma sixth_eq (k : ℕ) : sixth k = k*fifth k := by
  unfold sixth fifth
  rw [show (6:ℝ)/5=1+1/5 by norm_num, Real.rpow_add_of_nonneg (by positivity)
    (by norm_num) (by norm_num), Real.rpow_one]

lemma fifth_one (hk : 1 ≤ k) : 1 ≤ fifth k :=
  Real.one_le_rpow (by exact_mod_cast hk) (by norm_num)

theorem marked (hk : 1 ≤ k) (hn : 200*sixth k ≤ n) (e : Fin k → ℕ)
    (he : (∑ i, e i) = n.choose 2) :
    ∃ c : Fin n → Fin n → Fin k, Matches e c ∧
      ∃ Y j p, Mark c univ Y j p := by
  let r := ⌈fifth k⌉₊
  have one := fifth_one hk
  have ceil : fifth k ≤ r := Nat.le_ceil _
  have pr : 1 ≤ r := by exact_mod_cast one.trans ceil
  have ru : (r:ℝ) ≤ 2*fifth k := by linarith [Nat.ceil_lt_add_one (by linarith : 0 ≤ fifth k)]
  have a : k ≤ r^5 := by
    have l := pow_le_pow_left₀ (by linarith : 0 ≤ fifth k) ceil 5
    rw [fifth_pow] at l
    exact_mod_cast l
  have b : r^5 ≤ 32*k := by
    have l := pow_le_pow_left₀ (Nat.cast_nonneg r) ru 5
    rw [mul_pow,fifth_pow] at l
    norm_num at l
    exact_mod_cast l
  have big : 100*k*r ≤ n := by
    rw [sixth_eq] at hn
    exact_mod_cast (show 100*(k:ℝ)*r ≤ n by
      linarith only [hn,mul_le_mul_of_nonneg_left ru (Nat.cast_nonneg k)])
  exact design hk pr a b big e he

theorem universal (hk : 1 ≤ k) (hn : 200*sixth k ≤ n) (e : Fin k → ℕ)
    (he : (∑ i, e i) = n.choose 2) :
    ∃ c : Fin n → Fin n → Fin k, Matches e c ∧
      ∀ m ≥ 4, ¬ Graph.Copy c (range (2*m+1)) (loose m) := by
  obtain ⟨c,p,Y,j,g,mk⟩ := marked hk hn e he
  exact ⟨c,p,fun _ hm => obstruction mk hm⟩

def ExactStart (m k N : ℕ) := IsLeast {n | Graph.Universal (range (2*m+1)) (loose m) k n} N

theorem upper (hk : 1 ≤ k) (hm : 4 ≤ m) :
    ∃ N, ExactStart m k N ∧ (N:ℝ) ≤ 201*sixth k := by
  classical
  have g : Graph.Universal (range (2*m+1)) (loose m) k ⌈200*sixth k⌉₊ := by
    intro n hn e he
    obtain ⟨c,p,r⟩ := universal hk ((Nat.le_ceil _).trans (Nat.cast_le.mpr hn)) e he
    exact ⟨c,p.1,p.2,r _ hm⟩
  have ex : ∃ n, Graph.Universal (range (2*m+1)) (loose m) k n := ⟨_,g⟩
  refine ⟨Nat.find ex,Nat.isLeast_find ex,?_⟩
  have one : 1 ≤ sixth k := by
    rw [sixth_eq]
    exact one_le_mul_of_one_le_of_one_le (by exact_mod_cast hk) (fifth_one hk)
  have h : (Nat.find ex : ℝ) ≤ ↑⌈200*sixth k⌉₊ := Nat.cast_le.mpr (Nat.find_min' ex g)
  linarith [Nat.ceil_lt_add_one (by linarith : 0 ≤ 200*sixth k)]

theorem drop (M : ℝ) (hm : 0 ≤ M) :
    ∀ᶠ k : ℕ in atTop, ∃ L, ExactStart 3 k L ∧ ∀ m ≥ 4,
      ∃ N, ExactStart m k N ∧ M*N < L := by
  obtain ⟨D,dp,ord⟩ := family_order chain_member
  have logs : Tendsto (fun k : ℕ => Real.log k) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [regular,ord,logs.eventually (eventually_ge_atTop ((201*M*D)^5))] with k reg low big
  obtain ⟨L,lt,l,_⟩ := low
  have eq (N : ℕ) : Graph.Universal (range (2*3+1)) (loose 3) k N ↔ Graph.Universal univ Graph.Chain k N := by
    refine ⟨?_,fun h n hn e he => ?_⟩
    · intro h n hn e he
      obtain ⟨c,sc,w,no⟩ := h n hn e he
      refine ⟨c,sc,w,?_⟩
      rintro ⟨f,i,r⟩
      let u : ℕ → Fin 7 := fun x => ⟨x%7, Nat.mod_lt _ (by decide)⟩
      have bi (a) (p : a ∈ range (2*3+1)) : (u a).val = a := Nat.mod_eq_of_lt (mem_range.mp p)
      have adj (a) (ha : a ∈ range (2*3+1)) (b) (hb : b ∈ range (2*3+1))
          (ab : loose 3 a b) : Graph.Chain (u a) (u b) := by
        obtain ⟨ne,j,hj,p⟩ := ab
        unfold Graph.Chain
        have := bi a ha
        have := bi b hb
        omega
      have inj : Set.InjOn u ↑(range (2*3+1)) := by
        intro a ha b hb e'
        exact (bi a ha).symm.trans ((congrArg Fin.val e').trans (bi b hb))
      apply no
      refine ⟨f ∘ u,fun _ ha _ hb d => inj ha hb (i (mem_univ _) (mem_univ _) d),?_⟩
      intro a ha b hb ab x hx y hy xy d
      exact (r _ (mem_univ _) _ (mem_univ _) (adj a ha b hb ab) _ (mem_univ _)
        _ (mem_univ _) (adj x hx y hy xy) d).imp
        (fun e => ⟨inj ha hx e.1,inj hb hy e.2⟩) (fun e => ⟨inj ha hy e.1,inj hb hx e.2⟩)
    obtain ⟨c,sc,w,no⟩ := h n hn e he
    exact ⟨c,sc,w,fun copy => no (restrict_copy (loose_contains le_rfl) copy)⟩
  have same : ExactStart 3 k L := by unfold ExactStart; simp_rw [eq]; exact lt
  refine ⟨L,same,?_⟩
  intro m h
  obtain ⟨N,ns,n⟩ := upper reg.pos h
  refine ⟨N,ns,lt_of_le_of_lt (mul_le_mul_of_nonneg_left n hm) (lt_of_le_of_lt ?_ l)⟩
  rw [le_div_iff₀ (by positivity : (0:ℝ)<D),sixth_eq,rate]
  have pos := reg.big
  have cp : 201*M*D*fifth k ≤ unit k := by
    apply le_of_pow_le_pow_left₀ (by decide : (5:ℕ) ≠ 0) (by linarith)
    rw [mul_pow,fifth_pow]
    have t := reg.eq
    have z := mul_le_mul_of_nonneg_left reg.upper (by positivity : 0 ≤ unit k ^ 3)
    have q : (k:ℝ) ≤ unit k ^ 4 := by linarith
    linarith only [mul_le_mul (big.trans reg.upper) q (Nat.cast_nonneg _) (by linarith)]
  linarith only [mul_le_mul_of_nonneg_left cp (Nat.cast_nonneg k)]
end Rainbow.Nested
