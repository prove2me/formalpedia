-- Prove2me | Theorems.hex_e5.hex_da.Thm_Formalism_FourierDecayAlt_P_LevelPointCoordinates_WordIndPf_pr_fst_alg
-- name    : Formalism.FourierDecayAlt.P.LevelPointCoordinates.WordIndPf.pr_fst_alg
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T00:45:21.059626+00:00
-- url     : https://prove2.me/theorems/e5da8c5a-af51-50d4-83db-01bc1df796ed
-- title:
--   Word Ind Pf: pr fst alg
-- statement:
--   The Word Ind Pf construction uses the pr fst alg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/WordInduction/WordActionLetterSiteApply.lean#L85-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/WordInduction/WordActionLetterSiteApply.lean#L85-L85

import Definitions.hex_7f.hex_a5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelZeroKernel
import Definitions.hex_89.hex_09.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WordInduction_WordActionLetterSiteApply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped ContDiff ComplexConjugate
set_option linter.unusedSimpArgs false
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.LevelPointCoordinates Formalism.FourierDecayAlt.P.LevelPointCoordinates.WordIndPf
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {S : Type} [Fintype S] [DecidableEq S]
variable {V : Type} [AddCommGroup V] [Module ℂ V]

theorem Formalism.FourierDecayAlt.P.LevelPointCoordinates.WordIndPf.pr_fst_alg (Y : ℂ) : (algebraMap ℂ (Q.Pr V) Y).1 = algebraMap ℂ (Module.End ℂ V) Y := by sorry
