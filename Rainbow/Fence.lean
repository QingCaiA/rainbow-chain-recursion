import Rainbow.Common
import Rainbow.Overflow

open Finset
namespace Rainbow.Long
open Nested
variable {V C : Type*} [DecidableEq V] [DecidableEq C]
  {S T X Y Z : Finset V} {B D F : Finset C} {c : V → V → C}
  {v w y z x : V} {b A d q a t : ℕ}

def Brief (c : V → V → C) (S : Finset V) :=
  ∀ v w T F, Deep c S v → Deep c S w → ¬ Run c S 2 v w T F

lemma brief (sc : ∀ u v, c u v = c v u)
    (bad : ∀ v w T F, ¬ Run c S 6 v w T F) : Brief c S := by
  intro v w T P a b p
  have := p.count
  obtain ⟨z,Y,Q,g,_,_⟩ := push p b (X:=∅) (F:=∅) (by rw [card_empty];omega)
    (by rw [card_empty];omega) (disjoint_empty_right _) (disjoint_empty_right _)
  have := g.count
  obtain ⟨u,W,R,t,_,_⟩ := push (g.reverse sc) a (X:=∅) (F:=∅) (by rw [card_empty];omega)
    (by rw [card_empty];omega) (disjoint_empty_right _) (disjoint_empty_right _)
  exact bad _ _ _ _ t

lemma fence (sc : ∀ u v, c u v = c v u) (bad : Brief c S) (u : V) :
    ∃ (U : Finset V) (F : Finset C), U.card ≤ 15 ∧ F.card ≤ 15 ∧ u ∉ U ∧
      ∀ {v}, Deep c S v → ¬ Clear c S 1 u v U F := by
  by_cases e : ∃ v T P, Deep c S v ∧ Run c S 1 u v T P
  · obtain ⟨v,T,P,d,p⟩ := e
    have := p.count
    refine ⟨T.erase u,P,(card_erase_le ..).trans (by omega),by omega,by simp,?_⟩
    rintro w b ⟨Y,Q,q,l,g⟩
    exact bad _ _ _ _ d b ((p.reverse sc).join q
      (fun x hx hy => Classical.byContradiction fun ne =>
        disjoint_left.mp l hy (mem_erase.mpr ⟨ne,hx⟩)) g.symm)
  refine ⟨∅,∅,by simp,by simp,by simp,?_⟩
  rintro v d ⟨T,P,p,_,_⟩
  exact e ⟨v,T,P,d,p⟩
lemma gates6 (sc : ∀ u v, c u v = c v u) (bad : Brief c S) :
    ∃ f, (∀ v, (f v : Finset C).card ≤ 100) ∧ Gate c S (level c S) f := by
  classical
  have each (u : V) : ∃ D : Finset C, D.card ≤ 100 ∧ (u ∈ S →
      ∀ v ∈ S, ∀ x ∈ S, level c S u ≤ level c S v →
      Blade c S u (v,x) → ¬ Avoid c u v x D) := by
    have guard (U : Finset V) (F : Finset C) (a : U.card ≤ 40) (b : F.card ≤ 40)
        (e : u ∉ U)
        (h : ∀ v ∈ S, level c S u ≤ level c S v → ¬ Clear c S 1 u v U F) :
        ∃ D : Finset C, D.card ≤ 100 ∧ (u ∈ S →
          ∀ v ∈ S, ∀ x ∈ S, level c S u ≤ level c S v →
          Blade c S u (v,x) → ¬ Avoid c u v x D) := by
      refine ⟨F ∪ U.image (c u), (card_union_le ..).trans
        ((Nat.add_le_add b (card_image_le.trans a)).trans (by decide)),?_⟩
      intro us v vs x _ l g k
      exact h _ vs l (clearOne us g e
        (fun m => k.1 (mem_union_right _ (mem_image_of_mem _ m)))
        (fun m => k.2.1 (mem_union_right _ (mem_image_of_mem _ m)))
        ⟨fun m => k.1 (mem_union_left _ m),fun m => k.2.1 (mem_union_left _ m),
          fun m => k.2.2 (mem_union_left _ m)⟩)
    by_cases s : Strong c S u
    · by_cases d : Deep c S u
      · obtain ⟨U,F,bu,bf,o,cut⟩ := fence sc bad u
        apply guard U F (bu.trans (by decide)) (bf.trans (by decide)) o
        intro v _ l
        have dv : Deep c S v := by
          simp only [level,if_pos s,if_pos d] at l
          split_ifs at l <;> first | assumption | omega
        exact cut dv
      obtain ⟨U,F,z⟩ := stops c S u
      apply guard U F (z.1.trans (by decide)) (z.2.1.trans (by decide)) z.2.2.1
      intro v _ l p
      have sv : Strong c S v := by
        by_contra n
        simp [level,n,s,d] at l
      obtain ⟨w,j⟩ := longer sv p z.1 z.2.1
      exact z.2.2.2 d _ j
    unfold Strong Supply at s
    push_neg at s
    obtain ⟨U,F,a,b,e,h⟩ := s
    exact guard U F a b e (fun v _ _ => h v)
  choose f sz fail using each
  refine ⟨f,sz,?_⟩
  intro u hu v hv x hx l b
  by_contra! p
  exact fail u hu v hv x hx l b p

lemma leftover6 (H : Caps c S B b A) (bad : Brief c S)
    (bd : b ≤ d) (tp : 0 < t) (lim : S.card*A*t ≤ (d*b)^2) (bal : A*d ≤ t*(d*b))
    (sq : ∃ p : ℕ, b ≤ p ∧ p^2 ≤ d*b ∧ S.card^2*b ≤ p^4) :
    mass c S B ≤ 1800000000000000000*(d*b) +
      2 * ∑ x ∈ rowsOver c S B d, (nbr c S B x).card := by
  obtain ⟨f,fs,h⟩ := gates6 H.sym bad
  let U := rowsOver c S B d
  let Z := S \ U
  have sub : Z ⊆ S := sdiff_subset
  have rest (v) (hv : v ∈ Z) : (nbr c Z B v).card ≤ 10000000*d := by
    have a := mem_sdiff.mp hv
    apply (card_le_card (filter_subset_filter _ sub)).trans
    exact le_of_not_gt (fun t => a.2 (mem_filter.mpr ⟨a.1,t⟩))
  obtain ⟨e,be,ec,l⟩ := sq
  have sm := bounded (H.sub sub Subset.rfl) (h.cut sub) (fun v _ => level_lt ..) fs rest
    (by omega) tp (le_trans (by gcongr) (lim.trans (by gcongr;omega)))
    (by linarith only [Nat.mul_le_mul_left 10000000 bal]) ⟨e,be,ec.trans (by gcongr;omega),le_trans (by gcongr) l⟩
  have e : S \ Z = U := Finset.sdiff_sdiff_eq_self (filter_subset _ _)
  have z := mass_drop H.sym B sub
  rw [e] at z
  change _ ≤ _ + 2 * ∑ x ∈ U, _ 
  linarith only [z,sm]

lemma swarm6 (H : Caps c S B b A) (bad : Brief c S)
    (bd : b ≤ d) (tp : 0 < t) (lim : S.card*A*t ≤ (d*b)^2) (bal : A*d ≤ t*(d*b))
    (sq : ∃ p : ℕ, b ≤ p ∧ p^2 ≤ d*b ∧ S.card^2*b ≤ p^4)
    (big : 1800000000000000000*(d*b)+2*(m*S.card) < mass c S B) :
    m ≤ (rowsOver c S B d).card := by
  have z := leftover6 H bad bd tp lim bal sq
  by_contra! small
  have l := sum_le_sum (s:=rowsOver c S B d) (fun x _ =>
    show (nbr c S B x).card ≤ S.card from card_filter_le ..)
  rw [sum_const,smul_eq_mul] at l
  have := l.trans (Nat.mul_le_mul_right _ small.le)
  omega


end Rainbow.Long
