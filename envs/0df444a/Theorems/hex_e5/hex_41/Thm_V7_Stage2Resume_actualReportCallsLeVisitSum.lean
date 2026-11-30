-- Prove2me | Theorems.hex_e5.hex_41.Thm_V7_Stage2Resume_actualReportCallsLeVisitSum
-- name    : V7.Stage2Resume.actualReportCallsLeVisitSum
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T11:13:23.605475+00:00
-- url     : https://prove2.me/theorems/e541cb65-4f1b-5bf3-a6f3-944554b07713
-- title:
--   Stage2 Resume: actual Report Calls Le Visit Sum
-- statement:
--   The Stage2 Resume construction uses the actual Report Calls Le Visit Sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage2Resume/Transport.lean#L82-L112
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage2Resume/Transport.lean#L82-L112

import Definitions.hex_c1.hex_02.Def_V7_Proofs_Stage2Resume_Positivity
import Definitions.hex_28.hex_fd.Def_V7_Proofs_Stage2Resume_Transport
set_option autoImplicit true
open V7
open V7.Stage2Resume
open scoped BigOperators

theorem V7.Stage2Resume.actualReportCallsLeVisitSum {d : ℕ} {eps C a : ℝ}
    (visits : List ControllerVisit) (reports : List (TrialReport d))
    (hlen : visits.length = reports.length)
    (henvelope : ∀ i < reports.length, ∃ visit report,
      VisitAt visits i visit ∧ ReportAt reports i report ∧
      (report.calls : ℝ) ≤ C * (visit.M * visit.D / eps) ^ a) :
    (((reports.map (fun report => report.calls)).sum : ℕ) : ℝ) ≤
      C * (visits.map (fun visit => (visit.M * visit.D / eps) ^ a)).sum := by sorry
