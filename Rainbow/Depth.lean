import Rainbow.Run
import Rainbow.Dense

open Finset
namespace Rainbow.Long
open Nested
variable {V C : Type*} [DecidableEq V] [DecidableEq C]
  {S T X Y Z : Finset V} {B D F : Finset C} {c : V → V → C}
  {v w y z x : V} {b A d q a t : ℕ}

variable {n m h : ℕ} {P Q : Finset C} {i j : C}
def Short (c : V → V → C) (S : Finset V) :=
  ∀ n, 5 ≤ n → ∀ v w T P, ¬ Run c S n v w T P

abbrev Strong (c : V → V → C) (S : Finset V) (v : V) := Supply c S v 1 40
abbrev Deep (c : V → V → C) (S : Finset V) (v : V) := Supply c S v 2 15

lemma push (p : Run c S n v w T P) (g : Supply c S w m h)
    (tn : T.card + X.card ≤ h) (pn : P.card + F.card ≤ h)
    (tx : Disjoint T X) (pf : Disjoint P F) :
    ∃ z, Clear c S (n+m) v z X F := by
  obtain ⟨z,q⟩ := g (T.erase w ∪ X) (P ∪ F)
    ((card_union_le ..).trans ((Nat.add_le_add_right (card_erase_le ..) _).trans tn))
    ((card_union_le ..).trans pn) (by simp [disjoint_left.mp tx p.ends.2])
  exact ⟨z,Clear.join p q tx pf⟩

lemma trap (sc : ∀ u v, c u v = c v u) (bad : Short c S)
    (p : Run c S n v w T P) (a : Supply c S v m 15) (b : Supply c S w h 15)
    (_len : n ≤ 3) (k : n+h ≤ 5) (l : 5 ≤ n+h+m) : False := by
  have := p.count
  obtain ⟨z,Y,Q,g,_,_⟩ := push p b (X:=∅) (F:=∅) (by rw [card_empty];omega)
    (by rw [card_empty];omega) (disjoint_empty_right _) (disjoint_empty_right _)
  have := g.count
  obtain ⟨u,W,R,t,_,_⟩ := push (g.reverse sc) a (X:=∅) (F:=∅) (by rw [card_empty];omega)
    (by rw [card_empty];omega) (disjoint_empty_right _) (disjoint_empty_right _)
  exact bad _ l _ _ _ _ t

lemma strong15 (a : Strong c S v) : Supply c S v 1 15 :=
  fun U F h g => a U F (by omega) (by omega)

def Stop (c : V → V → C) (S : Finset V) (v : V) (U : Finset V) (F : Finset C) :=
  U.card ≤ 15 ∧ F.card ≤ 15 ∧ v ∉ U ∧
    (¬ Deep c S v → ∀ w, ¬ Clear c S 2 v w U F)

lemma stops (c : V → V → C) (S : Finset V) (v : V) :
    ∃ U F, Stop c S v U F := by
  by_cases hv : Deep c S v
  · exact ⟨∅,∅,by simp [Stop,hv]⟩
  unfold Deep Supply at hv
  push_neg at hv
  obtain ⟨U,F,a,b,d,e⟩ := hv
  exact ⟨U,F,a,b,d,fun _ => e⟩

lemma longer (a : Strong c S w) (p : Clear c S 1 v w X F)
    (u : X.card ≤ 15) (f : F.card ≤ 15) :
    ∃ z, Clear c S 2 v z X F := by
  obtain ⟨T,P,g,e,l⟩ := p
  have := g.count
  exact push g a (by omega) (by omega) e l

lemma Stop.hit (s : Stop c S v X F) (d : ¬Deep c S v) (w0 : w ∉ X)
    (a : Strong c S w) (p : Port c S v w i) : i ∈ F := by
  by_contra out
  obtain ⟨n,l,g⟩ := p.2 X F (s.1.trans (by decide)) (s.2.1.trans (by decide)) s.2.2.1 w0 out
  rcases l with rfl|rfl
  · obtain ⟨z,t⟩ := longer a g s.1 s.2.1
    exact s.2.2.2 d z t
  exact s.2.2.2 d w g

lemma deepPair (sc : ∀ u v, c u v = c v u) (bad : Short c S)
    (dv : Deep c S v) (dw : Deep c S w) (p : Port c S v w i) : False := by
  obtain ⟨n,l,T,P,g,_,_⟩ := p.2 ∅ ∅ (by simp) (by simp) (by simp) (by simp) (by simp)
  exact trap sc bad g dv dw (by omega) (by omega) (by omega)

/-- A two-piece route between a deep end and a strong end is impossible.
One piece of length two already suffices. -/
lemma turn (sc : ∀ u v, c u v = c v u) (bad : Short c S)
    (dw : Deep c S w) (av : Strong c S v) (a : Strong c S z) (ne : w ≠ z)
    (p : Port c S v w i) (q : Port c S v z j) (diff : i ≠ j) : False := by
  obtain ⟨n,l,T,P,g,e,f⟩ := p.2 {z} {j} (by simp) (by simp) (by simpa using q.1)
    (by simpa using ne) (by simpa using diff)
  have := g.count
  have zt : z ∉ T := by simpa using e
  have jp : j ∉ P := by simpa using f
  obtain ⟨m,k,Y,Q,r,h,b⟩ := q.2 (T.erase v) P ((card_erase_le ..).trans (by omega))
    (by omega) (by simp) (fun t => zt (mem_of_mem_erase t)) jp
  have link := (g.reverse sc).join r (fun u hu hy => by
    exact Classical.byContradiction fun hx => disjoint_left.mp h hy (mem_erase.mpr ⟨hx,hu⟩)) b.symm
  by_cases d : n=2
  · subst n
    exact trap sc bad g (strong15 av) dw (by decide) (by decide) (by decide)
  exact trap sc bad link dw (strong15 a) (by omega) (by omega) (by omega)

end Rainbow.Long
