-- Prove2me | Theorems.hex_f4.hex_54.Thm_PI_UnitaryGroupMassFormula_BetaLUniq_GN_adj_last
-- name    : PI.UnitaryGroupMassFormula.BetaLUniq.GN.adj_last
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T04:02:52.966529+00:00
-- url     : https://prove2.me/theorems/f4540cef-1fb7-4d71-852a-d5d02ad15cfb
-- title:
--   GN: adj last
-- statement:
--   The GN construction uses the adj last property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/BetaUniqueness/GramNondeg.lean#L17-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/BetaUniqueness/GramNondeg.lean#L17-L20

import Mathlib
import Definitions.hex_33.hex_a8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaUniqueness_Skeleton
import Definitions.hex_fd.hex_02.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaUniqueness_Lemmas
import Definitions.hex_aa.hex_aa.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaUniqueness_GramNondeg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Module Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.BetaLUniq
open PI.UnitaryGroupMassFormula.BetaLUniq.GN
variable {E : Type} [Field E] [StarRing E]

theorem PI.UnitaryGroupMassFormula.BetaLUniq.GN.adj_last {r : ℕ} (Z : Matrix (Fin (r + 1)) (Fin (r + 1)) E) :
    adjugate Z (Fin.last r) (Fin.last r) = det (Z.submatrix Fin.castSucc Fin.castSucc) := by sorry
