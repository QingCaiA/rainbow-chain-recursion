import Rainbow.Height

open Finset
namespace Rainbow.Ascend
open Nested Long
variable {V C : Type*} [DecidableEq V] [DecidableEq C]
  {S T X Y Z : Finset V} {B D F P Q : Finset C} {c : V → V → C}
  {v w y z x : V} {b A d a t m n k : ℕ} {i j : C}

variable {U : V → Finset V} {f : V → Finset C}

def Link (c : V → V → C) (S : Finset V) (U : V → Finset V)
    (f : V → Finset C) (F : Finset C) (v w : V) :=
  v ∉ U w ∧ w ∉ U v ∧ ∃ i, Port c S v w i ∧ i ∉ F ∧ (i ∉ f v ∨ i ∉ f w)

lemma Link.flip (sc : ∀ u v, c u v = c v u) (h : Link c S U f F v w) :
    Link c S U f F w v := by
  obtain ⟨a,b,i,p,l,g⟩ := h
  exact ⟨b,a,i,p.reverse sc,l,g.symm⟩

lemma Link.up (sc : ∀ u v, c u v = c v u) (h : Link c S U f F v w)
    (wall : ∀ v, Wall c S v (U v) (f v)) (l : ht c S v ≤ ht c S w) :
    ht c S v < ht c S w ∧ ∃ i, Port c S v w i ∧ i ∉ F ∧ i ∈ f v ∧ i ∉ f w := by
  obtain ⟨a,b,i,p,g,r⟩ := h
  have e := (wall v).hit l b p
  have out := r.resolve_left (not_not.mpr e)
  exact ⟨lt_of_not_ge (fun t => out ((wall w).hit t a (p.reverse sc))),i,p,g,e,out⟩

lemma linkTwo (p : Port c S z v i) (q : Port c S v w j) (diff : i ≠ j) (ne : z ≠ w)
    (a : X.card ≤ 1) (b : F.card ≤ 1) (zx : z ∉ X) (vx : v ∉ X) (wx : w ∉ X)
    (ic : i ∉ F) (jc : j ∉ F) :
    ∃ n T P, 2 ≤ n ∧ n ≤ 4 ∧ Run c S n z w T P ∧ Disjoint T X ∧ Disjoint P F := by
  obtain ⟨l,g,T,P,t,d,e⟩ := p.2 (insert w X) (insert j F)
    ((card_insert_le ..).trans (by omega)) ((card_insert_le ..).trans (by omega))
    (by simp [ne,zx]) (by simp [q.1,vx]) (by simp [diff,ic])
  have z1 := t.count
  have wt : w ∉ T := fun m => disjoint_left.mp d m (mem_insert_self ..)
  have jp : j ∉ P := fun m => disjoint_left.mp e m (mem_insert_self ..)
  obtain ⟨r,k,u⟩ := q.2 (T.erase v ∪ X) (P ∪ F)
    ((card_union_le ..).trans (by have : (T.erase v).card ≤ T.card := card_erase_le;omega))
    ((card_union_le ..).trans (by omega)) (by simp [vx]) (by simp [wt,wx]) (by simp [jp,jc])
  obtain ⟨Y,Q,h,m,n⟩ := Clear.join t u (d.mono_right (subset_insert ..))
    (e.mono_right (subset_insert ..))
  exact ⟨l+r,_,_,by omega,by omega,h,m,n⟩

lemma linkThree {a' : C} (p : Port c S z v i) (q : Port c S v w j) (r : Port c S w x a')
    (ij : i ≠ j) (ia : i ≠ a') (ja : j ≠ a') (zw : z ≠ w) (zx : z ≠ x) (vx : v ≠ x) :
    ∃ n T P, 3 ≤ n ∧ Run c S n z x T P := by
  obtain ⟨l,T,P,g,m,t,d,e⟩ := linkTwo p q ij zw (X:={x}) (F:={a'})
    (by simp) (by simp) (by simpa using zx) (by simpa using vx) (by simpa using r.1)
    (by simpa using ia) (by simpa using ja)
  have := t.count
  have xt : x ∉ T := by simpa using d
  have ap : a' ∉ P := by simpa using e
  obtain ⟨h,u,Y,Q,k,y,f⟩ := r.2 (T.erase w) P ((card_erase_le ..).trans (by omega))
    (by omega) (by simp) (by simp [xt]) ap
  exact ⟨l+h,_,_,by omega,t.join k (fun a b c => Classical.byContradiction
    fun ne => disjoint_left.mp y c (mem_erase.mpr ⟨ne,b⟩)) f.symm⟩

def Near (c : V → V → C) (S : Finset V) (U : V → Finset V) (z v : V) :=
  v ∉ U z ∧ ∃ j, Port c S z v j

lemma Near.ne (h : Near c S U z v) : z ≠ v := by
  obtain ⟨_,_,p⟩ := h
  exact p.1

/-- If the anchor is at height one, split the middle class by whether
    it accepts a link from height one. -/
def Hot (c : V → V → C) (S : Finset V) (U : V → Finset V)
    (f : V → Finset C) (z v : V) :=
  3 ≤ ht c S v ∨ (2 ≤ ht c S v ∧ (2 ≤ ht c S z ∨
    ∃ y, ht c S y = 1 ∧ Near c S U z y ∧ Link c S U f (f z) y v))

lemma incompatibleUp (sc : ∀ u v, c u v = c v u) (bad : Below c S 7)
    (wall : ∀ v, Wall c S v (U v) (f v)) (az : 1 ≤ ht c S z)
    (av : 1 ≤ ht c S v) (nv : Near c S U z v) (nw : Near c S U z w)
    (l : ht c S v ≤ ht c S w) (p : Link c S U f (f z) v w) :
    ¬ (Hot c S U f z v ↔ Hot c S U f z w) := by
  intro eq
  obtain ⟨lt,i,q,out,iv,_⟩ := p.up sc wall l
  have hi := (ranks c S w).1
  by_cases low : ht c S v = 1
  · have a : Hot c S U f z w := .inr ⟨by omega,.inr ⟨v,low,nv,p⟩⟩
    have := eq.mpr a
    unfold Hot at this
    rcases this with h|⟨h,_⟩ <;> omega
  have high : 3 ≤ ht c S w := by omega
  have vz : ht c S z ≤ ht c S v := by
    by_contra! e
    obtain ⟨_,_,j⟩ := nw
    obtain ⟨n,b,T,P,t,_,_⟩ := j.2 ∅ ∅ (by simp) (by simp) (by simp) (by simp) (by simp)
    exact closeRun sc bad (by decide) t az (by omega) (by omega)
  rcases eq.mpr (.inl high) with a|⟨_,a|⟨y,h,ny,r⟩⟩
  · omega
  · obtain ⟨j,r⟩ := nv.2
    have jz := (wall z).hit vz nv.1 r
    obtain ⟨n,T,P,u,_,t,_,_⟩ := linkTwo r q (by rintro rfl;contradiction) nw.ne
      (X:=∅) (F:=∅) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
    exact closeRun sc bad (by decide) t az (by omega) (by omega)
  obtain ⟨_,j,g,t,_,d⟩ := r.up sc wall (by omega)
  obtain ⟨m,b⟩ := ny.2
  by_cases s : ht c S z ≤ ht c S y
  · have mz := (wall z).hit s ny.1 b
    obtain ⟨n,T,P,u,o⟩ := linkThree b g q (by rintro rfl;contradiction)
      (by rintro rfl;contradiction) (by rintro rfl;contradiction) nv.ne nw.ne
      (fun e => by subst y;omega)
    exact closeRun sc bad (by decide) o az (by omega) (by omega)
  obtain ⟨j,r⟩ := nv.2
  have jz := (wall z).hit vz nv.1 r
  obtain ⟨n,T,P,u,_,t,_,_⟩ := linkTwo r q (by rintro rfl;contradiction) nw.ne
    (X:=∅) (F:=∅) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
  exact closeRun sc bad (by decide) t az (by omega) (by omega)

lemma incompatible (sc : ∀ u v, c u v = c v u) (bad : Below c S 7)
    (wall : ∀ v, Wall c S v (U v) (f v)) (az : 1 ≤ ht c S z)
    (av : 1 ≤ ht c S v) (aw : 1 ≤ ht c S w) (nv : Near c S U z v) (nw : Near c S U z w)
    (p : Link c S U f (f z) v w) : ¬ (Hot c S U f z v ↔ Hot c S U f z w) := by
  rcases le_total (ht c S v) (ht c S w) with l|l
  · exact incompatibleUp sc bad wall az av nv nw l p
  exact fun e => incompatibleUp sc bad wall az aw nw nv l (p.flip sc) e.symm

end Rainbow.Ascend
