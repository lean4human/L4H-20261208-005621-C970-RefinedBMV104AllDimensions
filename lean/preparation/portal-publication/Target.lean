import Mathlib.Analysis.Normed.Algebra.MatrixExponential

/-- Each list is an ordered word. The first count is the number of `true` letters,
and the second count is the number of `false` letters. -/
def bmvWords : ℕ → ℕ → List (List Bool)
  | 0, 0 => [[]]
  | 0, m + 1 => (bmvWords 0 m).map (false :: ·)
  | n + 1, 0 => (bmvWords n 0).map (true :: ·)
  | n + 1, m + 1 =>
    (bmvWords n (m + 1)).map (true :: ·) ++
      (bmvWords (n + 1) m).map (false :: ·)

/-- Evaluate an ordered word with `true` standing for A and `false` for B. -/
def bmvEval {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℂ) :
    List Bool → Matrix (Fin d) (Fin d) ℂ
  | [] => 1
  | true :: w => A * bmvEval A B w
  | false :: w => B * bmvEval A B w

/-- The mean of the real parts of the `14.choose 4 = 1001` ordered word traces. -/
noncomputable def bmvMeanTenFour {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℂ) : ℝ :=
  ((bmvWords 10 4).map fun w => (Matrix.trace (bmvEval A B w)).re).sum / 1001

/-- Hägele's refined Bessis–Moussa–Villani lower bound at (10,4). -/
noncomputable def wishpool_target_prop : Prop :=
  ∀ (d : ℕ) (H K : Matrix (Fin d) (Fin d) ℂ),
    H.IsHermitian → K.IsHermitian →
    (Matrix.trace (NormedSpace.exp ((10 : ℝ) • H + (4 : ℝ) • K))).re ≤
      bmvMeanTenFour (NormedSpace.exp H) (NormedSpace.exp K)
