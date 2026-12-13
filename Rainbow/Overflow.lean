import Rainbow.Levels
import Rainbow.Relay

open Finset
namespace Rainbow.Long
open Nested
variable {V C : Type*} [DecidableEq V] [DecidableEq C]
  {S T X Y Z : Finset V} {B D F : Finset C} {c : V → V → C}
  {v w y z x : V} {b A d q a t : ℕ}

variable {f : V → Finset C} {m : ℕ}

noncomputable def rowsOver (c : V → V → C) (S : Finset V) (D : Finset C) (d : ℕ) :=
  S.filter fun u => 10000000*d < (nbr c S D u).card

lemma leftover (H : Caps c S B b A) (bad : Short c S)
    (bd : b ≤ d) (tp : 0 < t) (lim : S.card*A*t ≤ (d*b)^2) (bal : A*d ≤ t*(d*b))
    (sq : S.card^2*b ≤ b^4) :
    mass c S B ≤ 1800000000000000000*(d*b) +
      2 * ∑ x ∈ rowsOver c S B d, (nbr c S B x).card := by
  obtain ⟨f,fs,h⟩ := gates H.sym bad
  let U := rowsOver c S B d
  let Z := S \ U
  have sub : Z ⊆ S := sdiff_subset
  have rest (v) (hv : v ∈ Z) : (nbr c Z B v).card ≤ 10000000*d := by
    have a := mem_sdiff.mp hv
    apply (card_le_card (filter_subset_filter _ sub)).trans
    exact le_of_not_gt (fun t => a.2 (mem_filter.mpr ⟨a.1,t⟩))
  have sm := bounded (H.sub sub Subset.rfl) (h.cut sub) (fun v _ => level_lt ..) fs rest
    (by omega) tp (le_trans (by gcongr) (lim.trans (by gcongr;omega)))
    (by linarith only [Nat.mul_le_mul_left 10000000 bal]) ⟨b,le_rfl,by rw [pow_two];gcongr;omega,le_trans (by gcongr) sq⟩
  have e : S \ Z = U := Finset.sdiff_sdiff_eq_self (filter_subset _ _)
  have z := mass_drop H.sym B sub
  rw [e] at z
  change _ ≤ _ + 2 * ∑ x ∈ U, _ 
  linarith only [z,sm]

lemma swarm (H : Caps c S B b A) (bad : Short c S)
    (bd : b ≤ d) (tp : 0 < t) (lim : S.card*A*t ≤ (d*b)^2) (bal : A*d ≤ t*(d*b))
    (sq : S.card^2*b ≤ b^4)
    (big : 1800000000000000000*(d*b)+2*(m*S.card) < mass c S B) :
    m ≤ (rowsOver c S B d).card := by
  have z := leftover H bad bd tp lim bal sq
  by_contra! small
  have l := sum_le_sum (s:=rowsOver c S B d) (fun x _ =>
    show (nbr c S B x).card ≤ S.card from card_filter_le ..)
  rw [sum_const,smul_eq_mul] at l
  have := l.trans (Nat.mul_le_mul_right _ small.le)
  omega

lemma listed (K : Caps c S D d A) (h : Gate c S (level c S) f) (size : ∀ v, (f v).card ≤ 100)
    (v0 : v ∈ S) (hy : y ∈ nbr c S D v)
    (good : FinishAt c (nbr c S D v) v 101 y) :
    c v y ∈ f v ∨ c v y ∈ f y := by
  obtain ⟨ys,vy,_⟩ := mem_nbr.mp hy
  have one (F : Finset C) (sz : F.card ≤ 100) (out : c v y ∉ F) :
      ∃ x, Blade c S v (y,x) ∧ Avoid c v y x F := by
    obtain ⟨x,hx,ne,l,r,p⟩ := good {y} (insert (c v y) F)
      (by simp) ((card_insert_le ..).trans (by omega))
    obtain ⟨xs,vx,_⟩ := mem_nbr.mp hx
    simp only [mem_insert,mem_singleton,not_or] at ne l r
    exact ⟨x,⟨ys,xs,vy,vx,Ne.symm ne,Ne.symm r.1,Ne.symm l.1,p.symm⟩,out,r.2,l.2⟩
  by_contra! both
  rcases le_total (level c S v) (level c S y) with l|l
  · obtain ⟨x,b,k⟩ := one _ (size v) both.1
    exact k.2.2 (((h _ v0 _ ys _ b.right l b).resolve_left k.1).resolve_left k.2.1)
  obtain ⟨x,b,k⟩ := one _ (size y) both.2
  have e : Blade c S y (v,x) := ⟨v0,b.right,vy.symm,b.lr,b.vr,
    by change c y v ≠ c y x;rw [K.sym];exact b.first,
    by change c y v ≠ c v x;rw [K.sym];exact b.spokes,b.second.symm⟩
  have m := h _ ys _ v0 _ b.right l e
  rw [K.sym y v] at m
  exact k.2.1 ((m.resolve_left k.1).resolve_left k.2.2)

lemma overflow (K : Caps c S D d A) (h : Gate c S (level c S) f) (size : ∀ v, (f v).card ≤ 100)
    (v0 : v ∈ S) (high : 10000000*d < (nbr c S D v).card)
    (few : (nbr c S D v \ T).card ≤ 4000000*d) :
    (nbr c S D v).card ≤ 2*(T.filter fun y => v ≠ y ∧ c v y ∈ D ∩ f y).card := by
  classical
  let N := nbr c S D v
  let P := N.filter fun y => ¬ FinishAt c N v 101 y
  let Q := T.filter fun y => v ≠ y ∧ c v y ∈ D ∩ f y
  have price : P.card ≤ 1+2*(101+101*d+d)+2*101*d :=
    bridge_bad K v0 (filter_subset _ _) (fun _ p => (mem_filter.mp p).2)
  obtain ⟨R,cost,hit⟩ := shade K v0 (Subset.refl N) (f v)
  have sub : N ⊆ (N \ T) ∪ P ∪ R ∪ Q := by
    intro y hy
    by_cases t : y ∈ T
    · by_cases r : FinishAt c N v 101 y
      · rcases listed K h size v0 hy r with e|e
        · exact mem_union_left _ (mem_union_right _ (hit _ hy e))
        exact mem_union_right _ (mem_filter.mpr ⟨t,(mem_nbr.mp hy).2.1,mem_inter.mpr
          ⟨(mem_nbr.mp hy).2.2,e⟩⟩)
      exact mem_union_left _ (mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hy,r⟩)))
    exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_sdiff.mpr ⟨hy,t⟩)))
  have m := (card_le_card sub).trans (card_union_le ..)
  have := card_union_le ((N \ T) ∪ P) R
  have := card_union_le (N \ T) P
  have := K.pos
  have := Nat.mul_le_mul_right d (size v)
  change N.card ≤ 2*Q.card
  change 10000000*d < N.card at high
  change (N \ T).card ≤ _ at few
  omega

end Rainbow.Long
