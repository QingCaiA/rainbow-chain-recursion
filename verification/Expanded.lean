import Rainbow

/- Optional type ascriptions. Each check spells out the graph and quantifiers
   locally and adds no definitions or theorems to the project. -/
open Finset Filter

#check
  let target (m i j : ℕ) :=
    i ≠ j ∧ ∃ a < m, 2*a ≤ i ∧ i ≤ 2*a+2 ∧ 2*a ≤ j ∧ j ≤ 2*a+2
  let rainbow {k n : ℕ} (m : ℕ) (c : Fin n → Fin n → Fin k) :=
    ∃ f : ℕ → Fin n, Set.InjOn f ↑(range (2*m+1)) ∧
      ∀ x ∈ range (2*m+1), ∀ y ∈ range (2*m+1), target m x y →
      ∀ u ∈ range (2*m+1), ∀ v ∈ range (2*m+1), target m u v →
      c (f x) (f y) = c (f u) (f v) → (x=u ∧ y=v) ∨ (x=v ∧ y=u)
  let least (m k N : ℕ) :=
    IsLeast {b : ℕ | ∀ n ≥ b, ∀ w : Fin k → ℕ, (∑ i, w i) = n.choose 2 →
      ∃ c : Fin n → Fin n → Fin k, (∀ x y, c x y = c y x) ∧
        (∀ i, ((univ ×ˢ univ : Finset (Fin n × Fin n)).filter
          (fun p => p.1 ≠ p.2 ∧ c p.1 p.2 ∈ ({i} : Finset (Fin k)))).card = 2 * w i) ∧
        ¬ rainbow m c} N
  (Rainbow.Ascend.seven_order : ∃ L : ℕ, 0 < L ∧ ∀ᶠ k : ℕ in atTop, ∃ N,
      least 7 k N ∧ (k:ℝ)^((8:ℝ)/7) / L < N ∧ (N:ℝ) ≤ 59*(k:ℝ)^((8:ℝ)/7))

#check
  let target (m i j : ℕ) :=
    i ≠ j ∧ ∃ a < m, 2*a ≤ i ∧ i ≤ 2*a+2 ∧ 2*a ≤ j ∧ j ≤ 2*a+2
  let rainbow {k n : ℕ} (m : ℕ) (c : Fin n → Fin n → Fin k) :=
    ∃ f : ℕ → Fin n, Set.InjOn f ↑(range (2*m+1)) ∧
      ∀ x ∈ range (2*m+1), ∀ y ∈ range (2*m+1), target m x y →
      ∀ u ∈ range (2*m+1), ∀ v ∈ range (2*m+1), target m u v →
      c (f x) (f y) = c (f u) (f v) → (x=u ∧ y=v) ∨ (x=v ∧ y=u)
  let least (m k N : ℕ) :=
    IsLeast {b : ℕ | ∀ n ≥ b, ∀ w : Fin k → ℕ, (∑ i, w i) = n.choose 2 →
      ∃ c : Fin n → Fin n → Fin k, (∀ x y, c x y = c y x) ∧
        (∀ i, ((univ ×ˢ univ : Finset (Fin n × Fin n)).filter
          (fun p => p.1 ≠ p.2 ∧ c p.1 p.2 ∈ ({i} : Finset (Fin k)))).card = 2 * w i) ∧
        ¬ rainbow m c} N
  (Rainbow.Ascend.eight_order : ∃ L : ℕ, 0 < L ∧ ∀ᶠ k : ℕ in atTop, ∃ N,
      least 8 k N ∧ (k:ℝ)^((10:ℝ)/9) / L < N ∧ (N:ℝ) ≤ 75*(k:ℝ)^((10:ℝ)/9))

#check
  let target (m i j : ℕ) :=
    i ≠ j ∧ ∃ a < m, 2*a ≤ i ∧ i ≤ 2*a+2 ∧ 2*a ≤ j ∧ j ≤ 2*a+2
  let realizes {k n : ℕ} (w : Fin k → ℕ) (c : Fin n → Fin n → Fin k) :=
    (∀ x y, c x y = c y x) ∧
      ∀ i, ((univ ×ˢ univ : Finset (Fin n × Fin n)).filter
        (fun p => p.1 ≠ p.2 ∧ c p.1 p.2 ∈ ({i} : Finset (Fin k)))).card = 2 * w i
  let rainbow {k n : ℕ} (m : ℕ) (c : Fin n → Fin n → Fin k) :=
    ∃ f : ℕ → Fin n, Set.InjOn f ↑(range (2*m+1)) ∧
      ∀ x ∈ range (2*m+1), ∀ y ∈ range (2*m+1), target m x y →
      ∀ u ∈ range (2*m+1), ∀ v ∈ range (2*m+1), target m u v →
      c (f x) (f y) = c (f u) (f v) → (x=u ∧ y=v) ∨ (x=v ∧ y=u)
  (Rainbow.Cascade.universal : ∀ {k n r : ℕ}, 2 ≤ r → 1 ≤ k →
      (16*(r:ℝ)+10)*(k:ℝ)^(1+1/(2*r+1:ℝ)) ≤ n →
      ∀ w : Fin k → ℕ, (∑ i, w i) = n.choose 2 →
      ∃ c : Fin n → Fin n → Fin k, realizes w c ∧ ∀ m ≥ 2*r, ¬ rainbow m c)

#check
  let target (m i j : ℕ) :=
    i ≠ j ∧ ∃ a < m, 2*a ≤ i ∧ i ≤ 2*a+2 ∧ 2*a ≤ j ∧ j ≤ 2*a+2
  let rainbow {k n : ℕ} (m : ℕ) (c : Fin n → Fin n → Fin k) :=
    ∃ f : ℕ → Fin n, Set.InjOn f ↑(range (2*m+1)) ∧
      ∀ x ∈ range (2*m+1), ∀ y ∈ range (2*m+1), target m x y →
      ∀ u ∈ range (2*m+1), ∀ v ∈ range (2*m+1), target m u v →
      c (f x) (f y) = c (f u) (f v) → (x=u ∧ y=v) ∨ (x=v ∧ y=u)
  let least (m k N : ℕ) :=
    IsLeast {b : ℕ | ∀ n ≥ b, ∀ w : Fin k → ℕ, (∑ i, w i) = n.choose 2 →
      ∃ c : Fin n → Fin n → Fin k, (∀ x y, c x y = c y x) ∧
        (∀ i, ((univ ×ˢ univ : Finset (Fin n × Fin n)).filter
          (fun p => p.1 ≠ p.2 ∧ c p.1 p.2 ∈ ({i} : Finset (Fin k)))).card = 2 * w i) ∧
        ¬ rainbow m c} N
  (Rainbow.Cascade.upper : ∀ {k r m : ℕ}, 2 ≤ r → 2*r ≤ m → 1 ≤ k →
      ∃ N, least m k N ∧ (N:ℝ) ≤ (16*(r:ℝ)+11)*(k:ℝ)^(1+1/(2*r+1:ℝ)))
