-- trureturing-ref: 60e05b8f00446405fcf3d4251896a4c004852ef7
import Target
import D5.S0.Certificates.GiacomelliLogConcaveConeNonconvex

private theorem giacomelliSeq_eq {d : ℕ} (p q v0 : Fin d → ℝ) (m : ℕ) :
    giacomelliSeq p q v0 m = D5.S0.Certificates.GiacomelliLogConcaveConeNonconvex.seq p q v0 m := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases hm : m < d
    · rw [giacomelliSeq, D5.S0.Certificates.GiacomelliLogConcaveConeNonconvex.seq]
      simp only [dif_pos hm]
    · rw [giacomelliSeq, D5.S0.Certificates.GiacomelliLogConcaveConeNonconvex.seq]
      simp only [dif_neg hm] <;> apply Finset.sum_congr rfl
      all_goals
        intro k _
        have hk := k.isLt
        rw [ih (m - 1 - (k : ℕ)) (by omega)]

private theorem giacomelliConeInf_eq {d : ℕ} (p q : Fin d → ℝ) :
    giacomelliConeInf p q = D5.S0.Certificates.GiacomelliLogConcaveConeNonconvex.coneInf p q := by
  apply Set.ext
  intro v0
  have hseq : giacomelliSeq p q v0 = D5.S0.Certificates.GiacomelliLogConcaveConeNonconvex.seq p q v0 :=
    funext (giacomelliSeq_eq p q v0)
  have hop : giacomelliLogConcaveOp =
      D5.S0.Certificates.GiacomelliLogConcaveConeNonconvex.logConcaveOp := rfl
  simp only [giacomelliConeInf, D5.S0.Certificates.GiacomelliLogConcaveConeNonconvex.coneInf,
    Set.mem_setOf_eq, hseq, hop, iff_self]

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  apply D5.S0.Certificates.GiacomelliLogConcaveConeNonconvex.result
  intro d hd p q
  simpa only [giacomelliConeInf_eq p q] using h d hd p q
