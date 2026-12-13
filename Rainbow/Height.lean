import Rainbow.Depth

open Finset
namespace Rainbow.Ascend
open Nested Long
variable {V C : Type*} [DecidableEq V] [DecidableEq C]
  {S T X Y Z : Finset V} {B D F P Q : Finset C} {c : V → V → C}
  {v w y z x : V} {b A d a t m n k : ℕ} {i j : C}

def Below (c : V → V → C) (S : Finset V) (m : ℕ) :=
  ∀ n, m ≤ n → ∀ v w T P, ¬ Run c S n v w T P

lemma Below.inc (h : Below c S m) (le : m ≤ n) : Below c S n :=
  fun l hl => h l (le.trans hl)

abbrev Medium (c : V → V → C) (S : Finset V) (v : V) := Supply c S v 2 30
abbrev Tall (c : V → V → C) (S : Finset V) (v : V) := Supply c S v 3 21

noncomputable def ht (c : V → V → C) (S : Finset V) (v : V) : ℕ := by
  classical
  exact if Strong c S v then if Medium c S v then if Tall c S v then 3 else 2 else 1 else 0

lemma ranks (c : V → V → C) (S : Finset V) (v : V) : ht c S v < 4 ∧
    (1 ≤ ht c S v ↔ Strong c S v) ∧ (2 ≤ ht c S v ↔ Strong c S v ∧ Medium c S v) ∧
    (3 ≤ ht c S v ↔ Strong c S v ∧ Medium c S v ∧ Tall c S v) := by
  classical
  by_cases h : Strong c S v <;> by_cases g : Medium c S v <;> by_cases f : Tall c S v <;>
    simp [ht,h,g,f]

lemma rowSupply (hv : 1 ≤ ht c S v) : Supply c S v (ht c S v) 21 := by
  obtain ⟨l,p,q,r⟩ := ranks c S v
  by_cases u : 3 ≤ ht c S v
  · rw [show ht c S v = 3 by omega]
    exact (r.mp u).2.2
  by_cases g : 2 ≤ ht c S v
  · rw [show ht c S v = 2 by omega]
    exact fun _ _ a b => (q.mp g).2 _ _ (by omega) (by omega)
  rw [show ht c S v = 1 by omega]
  exact fun _ _ a b => p.mp hv _ _ (by omega) (by omega)

/-- The two extensions are made in sequence. Whenever the first already
    reaches the cutoff there is no need to reserve space for the second. -/
lemma closeRun (sc : ∀ u v, c u v = c v u) (bad : Below c S m) (cap : m ≤ 8)
    (p : Run c S n v w T P) (av : 1 ≤ ht c S v) (aw : 1 ≤ ht c S w)
    (len : m ≤ n + ht c S w + ht c S v) : False := by
  have n0 : n < m := lt_of_not_ge (fun ge => bad _ ge _ _ _ _ p)
  have := p.count
  obtain ⟨z,Y,Q,g,_,_⟩ := push p (rowSupply aw) (X:=∅) (F:=∅)
    (by rw [card_empty];omega) (by rw [card_empty];omega)
    (disjoint_empty_right _) (disjoint_empty_right _)
  have n1 : n+ht c S w < m := lt_of_not_ge (fun ge => bad _ ge _ _ _ _ g)
  have := g.count
  obtain ⟨u,W,R,t,_,_⟩ := push (g.reverse sc) (rowSupply av) (X:=∅) (F:=∅)
    (by rw [card_empty];omega) (by rw [card_empty];omega)
    (disjoint_empty_right _) (disjoint_empty_right _)
  exact bad _ len _ _ _ _ t

def Wall (c : V → V → C) (S : Finset V) (v : V) (U : Finset V) (F : Finset C) :=
  U.card ≤ 40 ∧ F.card ≤ 40 ∧ v ∉ U ∧
    ∀ w, ht c S v ≤ ht c S w → ∀ n, n=1 ∨ n=2 → ¬ Clear c S n v w U F

lemma summit (sc : ∀ u v, c u v = c v u) (bad : Below c S 8)
    (top : 3 ≤ ht c S v) : ∃ U F, Wall c S v U F := by
  have no (w T P) (a : 3 ≤ ht c S w) (p : Run c S 2 v w T P) : False :=
    closeRun sc bad le_rfl p (by omega) (by omega) (by omega)
  by_cases e : ∃ w T P, 3 ≤ ht c S w ∧ Run c S 1 v w T P
  · obtain ⟨w,T,P,d,p⟩ := e
    have := p.count
    refine ⟨T.erase v,P,(card_erase_le ..).trans (by omega),by omega,by simp,?_⟩
    rintro x hx n (rfl|rfl) ⟨Y,Q,q,l,g⟩
    · have join := (p.reverse sc).join q (fun u hu hy => Classical.byContradiction fun ne =>
        disjoint_left.mp l hy (mem_erase.mpr ⟨ne,hu⟩)) g.symm
      exact closeRun sc bad le_rfl join (by omega) (by omega) (by omega)
    exact no x _ _ (by omega) q
  refine ⟨∅,∅,by simp,by simp,by simp,?_⟩
  rintro w l n (rfl|rfl) ⟨T,P,p,_,_⟩
  · exact e ⟨w,T,P,by omega,p⟩
  exact no w _ _ (by omega) p

lemma walls (sc : ∀ u v, c u v = c v u) (bad : Below c S 8)
    (v : V) : ∃ U F, Wall c S v U F := by
  by_cases top : 3 ≤ ht c S v
  · exact summit sc bad top
  obtain ⟨_,h1,h2,h3⟩ := ranks c S v
  by_cases l : 2 ≤ ht c S v
  · have fail : ¬ Tall c S v :=
      fun f => top (h3.mpr ⟨(h2.mp l).1,(h2.mp l).2,f⟩)
    unfold Tall Supply at fail
    push_neg at fail
    obtain ⟨U,F,h,g,a,stop⟩ := fail
    refine ⟨U,F,by omega,by omega,a,?_⟩
    rintro w ge n (rfl|rfl) ⟨T,P,p,u,f⟩
    · have := p.count
      obtain ⟨z,t⟩ := push p (((ranks c S w).2.2.1.mp (l.trans ge)).2)
        (by omega) (by omega) u f
      exact stop z t
    have := p.count
    obtain ⟨z,t⟩ := push p ((ranks c S w).2.1.mp (by omega)) (by omega) (by omega) u f
    exact stop z t
  by_cases y : 1 ≤ ht c S v
  · have fail : ¬ Medium c S v := fun f => l (h2.mpr ⟨h1.mp y,f⟩)
    unfold Medium Supply at fail
    push_neg at fail
    obtain ⟨U,F,h,g,a,stop⟩ := fail
    refine ⟨U,F,by omega,by omega,a,?_⟩
    rintro w ge n (rfl|rfl) ⟨T,P,p,u,f⟩
    · have := p.count
      obtain ⟨z,t⟩ := push p ((ranks c S w).2.1.mp (by omega)) (by omega) (by omega) u f
      exact stop z t
    exact stop w ⟨_,_,p,u,f⟩
  have fail : ¬ Strong c S v := mt h1.mpr y
  unfold Strong Supply at fail
  push_neg at fail
  obtain ⟨U,F,h,g,a,stop⟩ := fail
  refine ⟨U,F,h,g,a,?_⟩
  rintro w _ n (rfl|rfl) ⟨T,P,p,u,f⟩
  · exact stop w ⟨_,_,p,u,f⟩
  cases p with
  | @step _ v y x w R Q hv blade tail _ _ _ =>
    have yy : y ∉ U := by
      exact disjoint_left.mp u (mem_insert_of_mem (mem_insert_of_mem tail.ends.1))
    have xx : x ∉ U := disjoint_left.mp u (mem_insert_of_mem (mem_insert_self ..))
    have b := (disjoint_union_left.mp f).1
    exact stop y (clearOne hv blade a yy xx (by simpa [ink,Avoid] using b))

lemma Wall.hit (wall : Wall c S v X F) (le : ht c S v ≤ ht c S w)
    (out : w ∉ X) (p : Port c S v w i) : i ∈ F := by
  by_contra no
  obtain ⟨n,l,g⟩ := p.2 X F (wall.1.trans (by decide)) (wall.2.1.trans (by decide))
    wall.2.2.1 out no
  exact wall.2.2.2 w le n l g

lemma lists (sc : ∀ u v, c u v = c v u) (bad : Below c S 8) :
    ∃ f, (∀ v, (f v : Finset C).card ≤ 100) ∧ Gate c S (ht c S) f := by
  choose U F h using walls sc bad
  refine ⟨fun v => F v ∪ (U v).image (c v),fun v => (card_union_le ..).trans
    ((Nat.add_le_add (h v).2.1 (card_image_le.trans (h v).1)).trans (by decide)),?_⟩
  intro u hu v _ x _ le b
  by_contra! k
  exact (h u).2.2.2 v le 1 (.inl rfl) (clearOne hu b (h u).2.2.1
    (fun m => k.1 (mem_union_right _ (mem_image_of_mem _ m)))
    (fun m => k.2.1 (mem_union_right _ (mem_image_of_mem _ m)))
    ⟨fun m => k.1 (mem_union_left _ m),fun m => k.2.1 (mem_union_left _ m),
      fun m => k.2.2 (mem_union_left _ m)⟩)

end Rainbow.Ascend
