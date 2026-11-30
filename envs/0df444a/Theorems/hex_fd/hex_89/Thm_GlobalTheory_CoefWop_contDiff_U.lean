-- Prove2me | Theorems.hex_fd.hex_89.Thm_GlobalTheory_CoefWop_contDiff_U
-- name    : GlobalTheory.CoefWop.contDiff_U
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T21:49:01.004127+00:00
-- url     : https://prove2.me/theorems/fd89512d-7bac-5a40-a6b6-3da4976dfb98
-- title:
--   Coef Wop: cont Diff U
-- statement:
--   The Coef Wop construction uses the cont Diff U property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/CoefInWeilOperatorTranslateAlgebraic.lean#L41-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/CoefInWeilOperatorTranslateAlgebraic.lean#L41-L52

import Mathlib
import Definitions.hex_8b.hex_6f.Def_Formalism_LocalToGlobal_KernelLattices_LateralTheory
import Definitions.hex_1b.hex_aa.Def_Formalism_LocalToGlobal_KernelLattices_DeterminantCokernelCount_CokernelIndexFactors_StatementB
import Definitions.hex_ba.hex_71.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_CoefInWeilOperatorTranslateAlgebraic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Classical Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker
open GlobalTheory GlobalTheory.CoefWop

theorem GlobalTheory.CoefWop.contDiff_U (D : D7) (T : Tor D) {N N' : ℕ} (x : VC D N N') (F : VC D N N' → ℂ)
    (hF : ContDiff ℂ ⊤ F) : ContDiff ℂ ⊤ (U D T x F) := by sorry
