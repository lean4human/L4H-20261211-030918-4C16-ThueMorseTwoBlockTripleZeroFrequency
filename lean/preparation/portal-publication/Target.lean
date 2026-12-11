import Mathlib

def wishpool_target_prop : Prop :=
  ∀ x : ℕ → Bool,
    x 0 = false →
    x 1 = false →
    (∀ n : ℕ,
      x (3 * n) = x (2 * n) ∧
      x (3 * n + 1) = x (2 * n + 1) ∧
      x (3 * n + 2) = !(x (2 * n + 1))) →
    Filter.Tendsto
      (fun N : ℕ =>
        (((Finset.range (N - 2)).filter
          (fun i => x i = false ∧ x (i + 1) = false ∧ x (i + 2) = false)).card : ℝ) /
          (N : ℝ))
      Filter.atTop (nhds (1 / 12 : ℝ))
