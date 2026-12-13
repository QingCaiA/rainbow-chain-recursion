import Rainbow.Teams

open Finset
namespace Rainbow.Ascend
open Nested Long
variable {V C : Type*} [DecidableEq V] [DecidableEq C]
  {S T X Y Z : Finset V} {B D F P Q : Finset C} {c : V → V → C}
  {v w y z x : V} {b A d a t m n k : ℕ} {i j : C}

variable {U : V → Finset V} {f : V → Finset C} {p r u e : ℕ}

lemma accessible (H : Caps c S B b A) (K : Caps c S D d A) (g : Fans c S D z Y d)
    (tiny : ∀ i ∈ D, mass c S {i} ≤ 2*a) (budget : A ≤ a*d)
    (sub : T ⊆ S) (wide : ∀ w ∈ T, 10000*b < (nbr c S B w).card)
    (side : ∀ w ∈ T, SparseSide c S Y B w b d) (db : d ≤ b)
    (stop : ∀ x, Wall c S x (U x) (f x)) :
    ∃ X ⊆ T, T.card ≤ X.card + (3*a+41) ∧ ∀ w ∈ X, Near c S U z w := by
  classical
  let X := T.filter (Near c S U z)
  let E := insert z (U z)
  let L := (T \ X) \ E
  have ls : L ⊆ T := sdiff_subset.trans sdiff_subset
  have bound : L.card ≤ 3*a := by
    apply limited H K g tiny budget (ls.trans sub) (fun w hw => wide w (ls hw))
      (fun w hw => side w (ls hw)) db (F:=∅) (by simp)
    intro w hw
    obtain ⟨a,e⟩ := mem_sdiff.mp hw
    simp only [E,mem_insert,not_or] at e
    refine ⟨Ne.symm e.1,∅,Subset.rfl,by simp,fun i p => ?_⟩
    exact ((mem_sdiff.mp a).2 (mem_filter.mpr ⟨ls hw,
      e.2,i,p⟩)).elim
  have s : T ⊆ X ∪ E ∪ L := by
    intro v h
    simp only [L,mem_union,mem_sdiff,h]
    tauto
  have p : E.card ≤ 41 := (card_insert_le ..).trans (by have := (stop z).1;omega)
  refine ⟨X,filter_subset _ _,?_,fun _ h => (mem_filter.mp h).2⟩
  have := card_le_card s
  have := card_union_le (X ∪ E) L
  have := card_union_le X E
  omega

lemma increase (H : Caps c S B b A) (le : b ≤ d) : Caps c S B d A :=
  ⟨H.sym,H.pos.trans le,H.sq.trans (Nat.pow_le_pow_left le _),H.all,
    fun i hi => (H.small i hi).trans (Nat.mul_le_mul_left _ le)⟩

lemma crowded (H : Caps c S B (r^(u+1)) (r^(p+2))) (bad : Below c S 8)
    (pr : 1 ≤ r) (sn : S.card ≤ r^(p+1)) (mb : mass c S B = 2*(m*r^(u+1)))
    (big : 100000000000000000000*r^p ≤ m)
    (up : u+1 ≤ p) (pu : p+3 ≤ 2*(u+1)) (ue : u+1 ≤ e)
    (et : 2*e ≤ p+(u+1)) (el : (p+1)*2+(u+1) ≤ e*4) :
    10000*r^u ≤ (rowsOver c S B (4*r^p)).card := by
  have pp (i j : ℕ) (l : i ≤ j) : r^i ≤ r^j := Nat.pow_le_pow_right pr l
  have rp : 0 < r^p := by positivity
  apply swarm4 H bad ((pp _ _ up).trans (by omega)) rp
  · apply le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ sn))
    rw [← pow_add,← pow_add, mul_assoc 4,← pow_add,mul_pow,← pow_mul]
    have := pp (p+1+(p+2)+p) ((p+(u+1))*2) (by omega)
    linarith only [this,Nat.zero_le (r^((p+(u+1))*2))]
  · have l := pp (p+2+p) (p+(p+(u+1))) (by omega)
    rw [pow_add r (p+2),pow_add r p (p+(u+1)),pow_add r p (u+1)] at l
    linarith only [l]
  · refine ⟨r^e,pp _ _ ue,?_,?_⟩
    · rw [← pow_mul,mul_assoc,← pow_add]
      exact (pp (e*2) (p+(u+1)) (by omega)).trans (by omega)
    apply le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left sn 2))
    rw [← pow_mul,← pow_add,← pow_mul]
    exact pp _ _ el
  · have pos : 0 < r^p*r^(u+1) := by positivity
    have eq : r^u*r^(p+1) = r^p*r^(u+1) := by rw [← pow_add,← pow_add];congr 1;omega
    linarith only [mb,Nat.mul_le_mul_right (r^(u+1)) big,
      Nat.mul_le_mul_left (10000*r^u) sn,eq,pos]

lemma sparseUnion {E : Finset C} (_L : Caps c S E (r^5) (r^9)) (H : Caps c S B (r^7) (r^9)) (_K : Caps c S D (r^6) (r^9))
    (pr : 1 ≤ r) (me : mass c S E = 2*(m*r^5)) (mb : mass c S B = 2*(m*r^7)) (md : mass c S D = 2*(m*r^6)) :
    (rowsOver c S B (r^7) ∪ rowsOver c S D (r^7) ∪ rowsOver c S E (r^7)).card * 10000 ≤ m := by
  apply Nat.le_of_mul_le_mul_right _ H.pos
  have l := card_union_le (rowsOver c S B (r^7)) (rowsOver c S D (r^7))
  have g := card_union_le (rowsOver c S B (r^7) ∪ rowsOver c S D (r^7)) (rowsOver c S E (r^7))
  linarith only [Nat.mul_le_mul_right (r^7) l,Nat.mul_le_mul_right (r^7) g,tallCost c S E (r^7),me,
    Nat.mul_le_mul_left m (Nat.pow_le_pow_right pr (show 5 ≤ 7 by decide)),tallCost c S B (r^7),tallCost c S D (r^7),
    mb,md,Nat.mul_le_mul_left m (Nat.pow_le_pow_right pr (show 6 ≤ 7 by decide)),
    Nat.zero_le (m*r^7)]

omit [DecidableEq V] in
lemma room (pr : 16 ≤ r) (sn : S.card ≤ r^8) :
    ∃ p : ℕ, r^5 ≤ p ∧ p^2 ≤ r^6*r^5 ∧ S.card^2*r^5 ≤ p^4 := by
  let p := Nat.sqrt (r^11)
  have base : 1 ≤ r := by omega
  have le : r^5 ≤ p := Nat.le_sqrt.mpr (by rw [← pow_add];exact Nat.pow_le_pow_right base (by decide))
  have h : 1 ≤ p := le_trans (show 0 < r^5 by positivity) le
  have sq : p^2 ≤ r^11 := by rw [pow_two];exact Nat.sqrt_le _
  have lower : r^11 ≤ 4*p^2 := by
    have lt : r^11 < (p+1)*(p+1) := Nat.lt_succ_sqrt _
    linarith only [lt,Nat.mul_self_le_mul_self (show p+1 ≤ 2*p by omega)]
  refine ⟨p,le,by rw [← pow_add];exact sq,?_⟩
  linarith only [Nat.mul_le_mul_right (r^5) (Nat.pow_le_pow_left sn 2),
    Nat.mul_le_mul_right (r^21) pr,Nat.pow_le_pow_left lower 2]

lemma nearTeam {col : V → ℕ} (H : Caps c S B (r^7) (r^9))
    (K : Caps c S D (r^5) (r^9)) (g : Fans c S D z Y (r^5))
    (tiny : ∀ i ∈ D, mass c S {i} ≤ 2*r^4)
    (wall : ∀ x, Wall c S x (U x) (f x))
    (many : 10000*r^u ≤ (rowsOver c S B (4*r^7)).card)
    (side : ∀ w ∈ rowsOver c S B (4*r^7), SparseSide c S Y B w (r^7) (r^5))
    (pr : 1 ≤ r) (lo : 4 ≤ u) (col2 : ∀ x, 1 ≤ ht c S x → col x < 2) :
    ∃ p < 2, Team c S B (r^7) (r^u) (Near c S U z) col p := by
  have wide (w) (hw : w ∈ rowsOver c S B (4*r^7)) :
      4000000*r^7 < (nbr c S B w).card := by have := (mem_filter.mp hw).2;omega
  obtain ⟨X,xs,xc,all⟩ := accessible H K g tiny (by rw [← pow_add])
    (show rowsOver c S B (4*r^7) ⊆ S from filter_subset _ _) (fun w hw => by have := wide w hw;omega) side
    (Nat.pow_le_pow_right pr (by decide)) wall
  have pos : 0 < r^u := by positivity
  exact selectTeam H (xs.trans (filter_subset _ _))
    (by have := Nat.pow_le_pow_right pr lo;omega) pos
    (fun v hv => ⟨wide v (xs hv),all v hv⟩) col2 (by decide)

end Rainbow.Ascend
