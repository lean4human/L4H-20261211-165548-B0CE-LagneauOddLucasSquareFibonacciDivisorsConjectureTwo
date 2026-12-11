import Mathlib

def wishpool_target_prop : Prop :=
  let lucasPair : ℕ → ℕ × ℕ :=
    Nat.rec (motive := fun _ => ℕ × ℕ) (2, 1)
      (fun _ pair => (pair.2, pair.1 + pair.2))
  let count : ℕ → ℕ := fun m =>
    Set.ncard {d : ℕ | 0 < d ∧ d ∣ ((lucasPair m).1 ^ 2 + 1) ∧
      ∃ k : ℕ, Nat.fib k = d}
  ∀ n : ℕ, count (6 * n + 1) = 2 ∧ count (6 * n + 5) = 2
