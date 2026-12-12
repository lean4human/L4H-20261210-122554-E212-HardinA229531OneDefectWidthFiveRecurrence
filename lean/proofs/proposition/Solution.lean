-- trureturing-ref: 1161e97e2525bf5f234321685d4420c8c52f30a4
import Target
import D5.S3.StatisticalMechanics.Potts.CrossedStripDefects.HardinA229531Strip

open D5.S3.StatisticalMechanics.Potts.StripDefects
open D5.S3.StatisticalMechanics.Potts.CrossedStripDefects

private theorem hardinA229531_tail_eq {q k : ℕ}
    (H V : Finset (Fin k × Fin k)) (r : Fin k → Fin q)
    (rs : List (Fin k → Fin q)) :
    HardinA229531Target.tailDefects H V r rs =
      DefectTransfer.tailDefects H V r rs := by
  induction rs generalizing r with
  | nil => rfl
  | cons t ts ih =>
    simp only [HardinA229531Target.tailDefects, DefectTransfer.tailDefects,
      ih, HardinA229531Target.bondDefects, DefectTransfer.bondDefects]

private theorem hardinA229531_defects_eq {q k : ℕ}
    (H V : Finset (Fin k × Fin k)) (rs : List (Fin k → Fin q)) :
    HardinA229531Target.defects H V rs = DefectTransfer.defects H V rs := by
  cases rs with
  | nil => rfl
  | cons r rs =>
    simp only [HardinA229531Target.defects, DefectTransfer.defects,
      hardinA229531_tail_eq, HardinA229531Target.bondDefects,
      DefectTransfer.bondDefects]

private theorem hardinA229531_count_eq (n : ℕ) :
    HardinA229531Target.a n = HardinA229531Strip.a n := by
  unfold HardinA229531Target.a HardinA229531Strip.a
  apply congrArg Finset.card
  ext A
  simp only [Finset.mem_filter, Finset.mem_univ, true_and,
    hardinA229531_defects_eq] <;> rfl

theorem wishpool_solution : wishpool_target_prop := by
  intro n
  simpa only [hardinA229531_count_eq] using HardinA229531Strip.result n
