import Mathlib

/-- The recurrence in equation (3) of arXiv:2604.14391v1, with initial coordinates in increasing index order. -/
noncomputable def giacomelliSeq {d : ℕ} (p q v0 : Fin d → ℝ) (m : ℕ) : ℝ :=
  if h : m < d then v0 ⟨m, h⟩ else
    ∑ k : Fin d, (p k * ((m - 1 : ℕ) : ℝ) + q k) * giacomelliSeq p q v0 (m - 1 - k)
termination_by m
decreasing_by
  have := k.isLt
  omega

/-- The operator of Definition 2.1. The membership test uses only the interior indices. -/
def giacomelliLogConcaveOp (a : ℕ → ℝ) (n : ℕ) : ℝ :=
  a n ^ 2 - a (n + 1) * a (n - 1)

/-- At depth i, the first index with a full dependence window is i. Depth zero tests the original terms. -/
def giacomelliConeInf {d : ℕ} (p q : Fin d → ℝ) : Set (Fin d → ℝ) :=
  {v0 | ∀ i n : ℕ, i ≤ n → 0 ≤ (giacomelliLogConcaveOp^[i] (giacomelliSeq p q v0)) n}

/-- The affirmative convexity claim in arXiv:2604.14391v1, §7(1), p. 13. -/
def wishpool_target_prop : Prop :=
  ∀ d : ℕ, 3 ≤ d → ∀ p q : Fin d → ℝ, Convex ℝ (giacomelliConeInf p q)
