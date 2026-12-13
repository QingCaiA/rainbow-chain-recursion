import Rainbow.Height
import Rainbow.Third
import Rainbow.Fence

open Finset
namespace Rainbow.Ascend
open Nested Long
variable {V C : Type*} [DecidableEq V] [DecidableEq C]
  {S T X Y Z : Finset V} {B D F P Q : Finset C} {c : V → V → C}
  {v w y z x : V} {b A d a t m n k : ℕ} {i j : C}

variable {r : V → ℕ} {F : V → Finset C} {f : V → Finset C}

/- The sample bound is applied separately to sixteen ordered pairs of ranks. -/
theorem bounded4 (H : Caps c S B b A) (h : Gate c S r F)
    (rk : ∀ v ∈ S, r v < 4) (size : ∀ v, (F v).card ≤ 100)
    (row : ∀ v ∈ S, (nbr c S B v).card ≤ d)
    (bd : b ≤ d) (tp : 0 < t) (lim : S.card*A*t ≤ (d*b)^2) (bal : A*d ≤ t*(d*b))
    (sq : ∃ p : ℕ, b ≤ p ∧ p^2 ≤ d*b ∧ S.card^2*b ≤ p^4) :
    mass c S B ≤ 320000000000*(d*b) := by
  let U := fun i => S.filter fun v => r v ≤ i
  let E := fun p : ℕ × ℕ => (pairs c (U p.1) B).filter fun e => r e.1 = p.1 ∧ r e.2 = p.2
  let G := (range 4 ×ˢ range 4).biUnion E
  have price : G.card ≤ 16*(10000000000*(d*b)) := by
    have len : (range 4 ×ˢ range 4).card = 16 := by simp
    rw [← len]
    apply card_biUnion_le_card_mul
    intro p _
    have sub : U p.1 ⊆ S := filter_subset _ _
    have m := card_le_card sub
    obtain ⟨e,be,ec,l⟩ := sq
    apply blockCost (H.sub sub Subset.rfl) (filter_subset _ _) (h.cut sub) size
      (fun v hv => (card_le_card (filter_subset_filter _ sub)).trans (row v (sub hv)))
      bd tp (le_trans (by gcongr) lim) bal ⟨e,be,ec,le_trans (by gcongr) l⟩
    · intro u hu i hi
      exact (mem_filter.mp hu).2.trans_eq (mem_filter.mp hi).2.1.symm
    intro i hi j hj
    exact ((mem_filter.mp hi).2.2.trans (mem_filter.mp hj).2.2.symm).le
  have good (u v) (hu : u ∈ S) (hv : v ∈ S) (ne : u ≠ v)
      (col : c u v ∈ B) (le : r v ≤ r u) : (u,v) ∈ G :=
    mem_biUnion.mpr ⟨(r u,r v),mem_product.mpr ⟨mem_range.mpr (rk _ hu),mem_range.mpr (rk _ hv)⟩,
      mem_filter.mpr ⟨mem_pairs.mpr ⟨mem_filter.mpr ⟨hu,le_rfl⟩,mem_filter.mpr ⟨hv,le⟩,ne,col⟩,rfl,rfl⟩⟩
  have sub : pairs c S B ⊆ G ∪ G.image Prod.swap := by
    rintro ⟨u,v⟩ hp
    obtain ⟨hu,hv,ne,col⟩ := mem_pairs.mp hp
    rcases le_total (r u) (r v) with l|l
    · exact mem_union_right _ (mem_image.mpr ⟨_,good v u hv hu ne.symm (by rwa [H.sym]) l,rfl⟩)
    exact mem_union_left _ (good u v hu hv ne col l)
  exact (card_le_card sub).trans ((card_union_le _ _).trans
    ((Nat.add_le_add price (card_image_le.trans price)).trans (by omega)))

lemma balance (H : Caps c S B b A) (bad : Below c S 8)
    (bd : b ≤ d) (tp : 0 < t) (lim : S.card*A*t ≤ (d*b)^2) (bal : A*d ≤ t*(d*b))
    (sq : ∃ p : ℕ, b ≤ p ∧ p^2 ≤ d*b ∧ S.card^2*b ≤ p^4) :
    mass c S B ≤ 3200000000000000000*(d*b) +
      2 * ∑ x ∈ rowsOver c S B d, (nbr c S B x).card := by
  obtain ⟨f,fs,h⟩ := lists H.sym bad
  let U := rowsOver c S B d
  let Z := S \ U
  have sub : Z ⊆ S := sdiff_subset
  have rest (v) (hv : v ∈ Z) : (nbr c Z B v).card ≤ 10000000*d := by
    have a := mem_sdiff.mp hv
    apply (card_le_card (filter_subset_filter _ sub)).trans
    exact le_of_not_gt (fun t => a.2 (mem_filter.mpr ⟨a.1,t⟩))
  obtain ⟨e,be,ec,l⟩ := sq
  have sm := bounded4 (H.sub sub Subset.rfl) (h.cut sub) (fun v _ => (ranks c S v).1) fs rest
    (by omega) tp (le_trans (by gcongr) (lim.trans (by gcongr;omega)))
    (by linarith only [Nat.mul_le_mul_left 10000000 bal]) ⟨e,be,ec.trans (by gcongr;omega),le_trans (by gcongr) l⟩
  have e : S \ Z = U := Finset.sdiff_sdiff_eq_self (filter_subset _ _)
  have z := mass_drop H.sym B sub
  rw [e] at z
  change _ ≤ _ + 2 * ∑ x ∈ U, _ 
  linarith only [z,sm]

lemma swarm4 (H : Caps c S B b A) (bad : Below c S 8)
    (bd : b ≤ d) (tp : 0 < t) (lim : S.card*A*t ≤ (d*b)^2) (bal : A*d ≤ t*(d*b))
    (sq : ∃ p : ℕ, b ≤ p ∧ p^2 ≤ d*b ∧ S.card^2*b ≤ p^4)
    (big : 3200000000000000000*(d*b)+2*(m*S.card) < mass c S B) :
    m ≤ (rowsOver c S B d).card := by
  have z := balance H bad bd tp lim bal sq
  by_contra! small
  have l := sum_le_sum (s:=rowsOver c S B d) (fun x _ =>
    show (nbr c S B x).card ≤ S.card from card_filter_le ..)
  rw [sum_const,smul_eq_mul] at l
  have := l.trans (Nat.mul_le_mul_right _ small.le)
  omega


lemma noted (K : Caps c S D d A) (h : Gate c S (ht c S) f) (size : ∀ v, (f v).card ≤ 100)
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
  rcases le_total (ht c S v) (ht c S y) with l|l
  · obtain ⟨x,b,k⟩ := one _ (size v) both.1
    exact k.2.2 (((h _ v0 _ ys _ b.right l b).resolve_left k.1).resolve_left k.2.1)
  obtain ⟨x,b,k⟩ := one _ (size y) both.2
  have e : Blade c S y (v,x) := ⟨v0,b.right,vy.symm,b.lr,b.vr,
    by change c y v ≠ c y x;rw [K.sym];exact b.first,
    by change c y v ≠ c v x;rw [K.sym];exact b.spokes,b.second.symm⟩
  have m := h _ ys _ v0 _ b.right l e
  rw [K.sym y v] at m
  exact k.2.1 ((m.resolve_left k.1).resolve_left k.2.2)

lemma excess (K : Caps c S D d A) (h : Gate c S (ht c S) f) (size : ∀ v, (f v).card ≤ 100)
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
      · rcases noted K h size v0 hy r with e|e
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

lemma anchor (K : Caps c S D d A) (bad : Below c S 8) (tiny : ∀ i ∈ D, mass c S {i} ≤ 2*a)
    (tp : 0 < t) (lim : S.card*A*t ≤ (b*d)^2) (bal : A*b ≤ t*(b*d))
    (db : d ≤ b) (sq : ∃ p : ℕ, d ≤ p ∧ p^2 ≤ b*d ∧ S.card^2*d ≤ p^4) (ts : T ⊆ S)
    (big : 3200000000000000000*(b*d) + 400*(T.card*a) < mass c S D) :
    ∃ z Y, Fans c S D z Y d ∧ ∀ y ∈ Y, y ∉ T := by
  have z := balance K bad db tp lim bal sq
  obtain ⟨f,size,h⟩ := lists K.sym bad
  let X := rowsOver c S D b
  have xs : X ⊆ S := filter_subset _ _
  by_contra! no
  have few (v) (hv : v ∈ X) : (nbr c S D v \ T).card ≤ 4000000*d := by
    by_contra! large
    obtain ⟨Y,ys,g⟩ := fan K (xs hv) sdiff_subset large
    obtain ⟨y,hy,e⟩ := no v Y g
    exact (mem_sdiff.mp (ys hy)).2 e
  have both := sum_le_sum (s:=X) fun v hv =>
    excess K h size (xs hv) ((Nat.mul_le_mul_left _ db).trans_lt (mem_filter.mp hv).2) (few v hv)
  rw [← mul_sum] at both
  have p := both.trans (Nat.mul_le_mul_left 2 (paid K tiny xs ts size))
  change _ ≤ _ + 2*∑ v ∈ X, (nbr c S D v).card at z
  linarith only [big,z,p]

end Rainbow.Ascend
