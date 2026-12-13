import Rainbow.Overflow

open Finset
namespace Rainbow.Long
open Nested
variable {V C : Type*} [DecidableEq V] [DecidableEq C]
  {S T X Y Z : Finset V} {B D F : Finset C} {c : V → V → C}
  {v w y z x : V} {b A d q a t : ℕ}

variable {f : V → Finset C} {m : ℕ}

lemma tallCost (c : V → V → C) (S : Finset V) (B : Finset C) (b : ℕ) :
    (rowsOver c S B b).card*(10000000*b) ≤ mass c S B := by
  let T := rowsOver c S B b
  rw [mass_rows,← smul_eq_mul,← sum_const]
  exact (sum_le_sum (s:=T) (fun _ e => (mem_filter.mp e).2.le)).trans
    (sum_le_sum_of_subset (filter_subset _ _))

lemma paid (K : Caps c S D d A) (tiny : ∀ i ∈ D, mass c S {i} ≤ 2*a)
    (xs : X ⊆ S) (ts : T ⊆ S) (size : ∀ y, (f y).card ≤ 100) :
    (∑ v ∈ X, (T.filter fun y => v ≠ y ∧ c v y ∈ D ∩ f y).card) ≤ T.card*(100*a) := by
  have e : (∑ v ∈ X, (T.filter fun y => v ≠ y ∧ c v y ∈ D ∩ f y).card) =
      ∑ y ∈ T, (X.filter fun v => v ≠ y ∧ c v y ∈ D ∩ f y).card := by
    simp only [card_filter];rw [sum_comm]
  rw [e,← smul_eq_mul,← sum_const]
  apply sum_le_sum
  intro y hy
  have sub : (X.filter fun v => v ≠ y ∧ c v y ∈ D ∩ f y) ⊆
      (D ∩ f y).biUnion fun i => nbr c S {i} y := by
    intro v hv
    obtain ⟨vx,ne,k⟩ := mem_filter.mp hv
    exact mem_biUnion.mpr ⟨_,k,mem_nbr.mpr ⟨xs vx,ne.symm,mem_singleton.mpr (K.sym ..)⟩⟩
  exact (card_le_card sub).trans ((card_biUnion_le_card_mul _ _ a fun _ hi =>
    degree_bound K.sym (ts hy) (tiny _ (mem_inter.mp hi).1)).trans
      (Nat.mul_le_mul_right _ ((card_le_card inter_subset_right).trans (size _))))

lemma third (K : Caps c S D d A) (bad : Short c S) (tiny : ∀ i ∈ D, mass c S {i} ≤ 2*a)
    (tp : 0 < t) (lim : S.card*A*t ≤ (d*d)^2) (bal : A*d ≤ t*(d*d))
    (sq : S.card^2*d ≤ d^4) (ts : T ⊆ S)
    (big : 1800000000000000000*(d*d) + 400*(T.card*a) < mass c S D) :
    ∃ z Y, Fans c S D z Y d ∧ ∀ y ∈ Y, y ∉ T := by
  have z := leftover K bad le_rfl tp lim bal sq
  obtain ⟨f,size,h⟩ := gates K.sym bad
  let X := rowsOver c S D d
  have xs : X ⊆ S := filter_subset _ _
  by_contra! no
  have few (v) (hv : v ∈ X) : (nbr c S D v \ T).card ≤ 4000000*d := by
    by_contra! large
    obtain ⟨Y,ys,g⟩ := fan K (xs hv) sdiff_subset large
    obtain ⟨y,hy,e⟩ := no v Y g
    exact (mem_sdiff.mp (ys hy)).2 e
  have both := sum_le_sum (s:=X) fun v hv =>
    overflow K h size (xs hv) (mem_filter.mp hv).2 (few v hv)
  rw [← mul_sum] at both
  have p := both.trans (Nat.mul_le_mul_left 2 (paid K tiny xs ts size))
  change _ ≤ _ + 2*∑ v ∈ X, (nbr c S D v).card at z
  linarith only [big,z,p]

end Rainbow.Long
