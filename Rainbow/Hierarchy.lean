import Rainbow.Third
import Rainbow.Common

open Finset
namespace Rainbow.Long
open Nested
variable {V C : Type*} [DecidableEq V] [DecidableEq C]
  {S T X Y Z : Finset V} {B D F : Finset C} {c : V → V → C}
  {v w y z x : V} {b A d q a t : ℕ}

variable {E : Finset C} {r m : ℕ}

set_option maxHeartbeats 1200000 in
theorem hierarchy
    (H : Caps c S B (r^5) (r^7)) (K : Caps c S D (r^4) (r^7))
    (J : Caps c S E (r^4) (r^7)) (tiny : ∀ i ∈ E, mass c S {i} ≤ 2*r^3)
    (pr : 1 ≤ r) (sn : S.card ≤ r^6)
    (mb : mass c S B = 2*(m*r^5)) (md : mass c S D = 2*(m*r^4))
    (me : mass c S E = 2*(m*r^3)) (big : 10000000000000000000*r^5 ≤ m) :
    ¬ Short c S := by
  intro bad
  let T := rowsOver c S B (r^5)
  have ts : T ⊆ S := filter_subset _ _
  have tc : T.card ≤ m/10000 := by
    apply (Nat.le_div_iff_mul_le (by decide : 0<10000)).mpr
    have l := tallCost c S B (r^5)
    rw [mb] at l
    change T.card*(10000000*r^5) ≤ _ at l
    apply Nat.le_of_mul_le_mul_right _ H.pos
    linarith only [l,Nat.zero_le (m*r^5)]
  have sq : S.card^2*r^4 ≤ (r^4)^4 :=
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left sn 2)).trans (by exact le_of_eq (by ring))
  obtain ⟨z,Y,g,lo⟩ := third J bad tiny (t:=r^3) (by positivity)
    ((Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ sn)).trans (by exact le_of_eq (by ring)))
    (by exact le_of_eq (by ring)) sq ts (by
      linarith only [me,Nat.mul_le_mul_right (r^3) big,
        Nat.mul_le_mul_right (r^3) ((Nat.le_div_iff_mul_le (by decide : 0<10000)).mp tc),
        show 0<r^8 by positivity])
  have az := firm J g.1 (by have := g.2.2.2; have := card_le_card g.2.1;omega)
  let X := rowsOver c S D (r^5)
  let W := rowsOver c S B (4*r^5)
  have xs : X ⊆ S := filter_subset _ _
  have ws : W ⊆ S := filter_subset _ _
  have xlen : 2000*r^3 ≤ X.card := by
    apply swarm K bad (Nat.pow_le_pow_right pr (by decide)) H.pos _ _ sq
    · linarith only [md,Nat.mul_le_mul_right (r^4) big,Nat.mul_le_mul_left (2000*r^3) sn,
        show 0<r^9 by positivity]
    · exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ sn)).trans (by exact le_of_eq (by ring))
    · simp only [← pow_add,mul_assoc];apply Nat.pow_le_pow_right pr;decide
  have wlen : 2000*r^4 ≤ W.card := by
    apply swarm H bad (by omega) H.pos
    · apply le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ sn))
      linarith only [Nat.pow_le_pow_right pr (show 18 ≤ 20 by decide),Nat.zero_le (r^20)]
    · linarith only [Nat.pow_le_pow_right pr (show 12 ≤ 15 by decide)]
    · apply le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left sn 2))
      simp only [← pow_add,← pow_mul];apply Nat.pow_le_pow_right pr;decide
    · linarith only [mb,Nat.mul_le_mul_right (r^5) big,Nat.mul_le_mul_left (2000*r^4) sn,
        show 0<r^10 by positivity]
  choose U F stop using stops c S
  have ab : r^4 ≤ r^5 := Nat.pow_le_pow_right pr (by decide)
  have wide (w) (hw : w ∈ W) : 10000*r^5 < (nbr c S B w).card := by
    have := (mem_filter.mp hw).2;omega
  have large (v) (hv : v ∈ X) : 4000000*r^5 < (nbr c S D v).card := by
    have := (mem_filter.mp hv).2;omega
  obtain ⟨L,l,lc,la⟩ := surround K J g tiny (by rw [← pow_add]) xs
    (fun v hv => by have := large v hv;omega) (fun _ _ => .inl le_rfl) le_rfl stop
  obtain ⟨R,u,uc,ua⟩ := surround H J g tiny (by rw [← pow_add]) ws wide
    (fun w hw => .inr fun y hy => by
      have m : (nbr c S B y).card ≤ 10000000*r^5 := le_of_not_gt fun e => lo y hy
        (mem_filter.mpr ⟨(mem_nbr.mp (g.2.1 hy)).1,e⟩)
      have := (mem_filter.mp hw).2
      omega) ab stop
  have K' : Caps c S D (r^5) (r^7) := ⟨K.sym,H.pos,H.sq,H.all,
    fun i hi => (K.small _ hi).trans (Nat.mul_le_mul_left _ ab)⟩
  have ar : r^3 ≤ r^4 := Nat.pow_le_pow_right pr (by decide)
  have tr : 0 < r^3 := by positivity
  exact common H K' K.small K.pos tr (by rw [← pow_add])
    (by rw [← pow_add];exact Nat.pow_le_pow_right pr (by decide)) stop az
    (l.trans xs) (u.trans ws) la ua (fun _ e => wide _ (u e)) (fun _ e => large _ (l e))
    (by omega) (by omega) bad

end Rainbow.Long
