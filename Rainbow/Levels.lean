import Rainbow.Depth

open Finset
namespace Rainbow.Long
open Nested
variable {V C : Type*} [DecidableEq V] [DecidableEq C]
  {S T X Y Z : Finset V} {B D F : Finset C} {c : V → V → C}
  {v w y z x : V} {b A d q a t : ℕ}

noncomputable def level (c : V → V → C) (S : Finset V) (v : V) : ℕ := by
  classical
  exact if Strong c S v then if Deep c S v then 2 else 1 else 0

lemma level_lt (c : V → V → C) (S : Finset V) (v : V) : level c S v < 3 := by
  unfold level
  split_ifs <;> decide

lemma level_pos (a : Strong c S v) : 1 ≤ level c S v := by
  simp only [level,if_pos a]
  split <;> decide

lemma gates (sc : ∀ u v, c u v = c v u) (bad : Short c S) :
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
      · apply guard ∅ ∅ (by simp) (by simp) (by simp)
        rintro v _ l ⟨T,P,g,_,_⟩
        have dv : Deep c S v := by
          simp only [level,if_pos s,if_pos d] at l
          split_ifs at l <;> first | assumption | omega
        exact trap sc bad g d dv (by decide) (by decide) (by decide)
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

end Rainbow.Long
