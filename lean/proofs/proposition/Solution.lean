-- trureturing-ref: 5946c2135a8058501e3e5253290a7f766ae1443c
import Target
import D5.S3.Quantum.Analysis.RefinedBMV.TenFour

private theorem bmvWords_eq_upstream (n m : ℕ) :
    bmvWords n m = RefinedBMV.balancedWords n m := by
  match n, m with
  | 0, 0 => simp only [bmvWords, RefinedBMV.balancedWords]
  | 0, m + 1 =>
      simp only [bmvWords, RefinedBMV.balancedWords, bmvWords_eq_upstream 0 m]
  | n + 1, 0 =>
      simp only [bmvWords, RefinedBMV.balancedWords, bmvWords_eq_upstream n 0]
  | n + 1, m + 1 =>
      simp only [bmvWords, RefinedBMV.balancedWords,
        bmvWords_eq_upstream n (m + 1), bmvWords_eq_upstream (n + 1) m]

private theorem bmvEval_eq_upstream {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℂ)
    (w : List Bool) : bmvEval A B w = RefinedBMV.evalWord A B w := by
  induction w with
  | nil => rfl
  | cons letter tail ih =>
      cases letter <;> simp only [bmvEval, RefinedBMV.evalWord, ih]

theorem wishpool_solution : wishpool_target_prop := by
  intro d H K hH hK
  unfold bmvMeanTenFour
  rw [bmvWords_eq_upstream]
  simp only [bmvEval_eq_upstream]
  apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 1001)).2
  simpa only [mul_comm] using RefinedBMV.exponential_bound104 H K hH hK
