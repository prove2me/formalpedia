-- Prove2me | Theorems.hex_ff.hex_fa.Thm_PI_FockOneDegW_Diag_omE_diag_monomial
-- name    : PI.FockOneDegW.Diag.omE_diag_monomial
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-25T05:30:57.857056+00:00
-- url     : https://prove2.me/theorems/fffa14c1-527b-4551-be16-b8835fc8efff
-- title:
--   Diag: om E diag monomial
-- statement:
--   The Diag construction uses the om E diag monomial property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/FockDegreeOne/OmEDiagMonomial.lean#L17-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/FockDegreeOne/OmEDiagMonomial.lean#L17-L49

import Definitions.hex_ce.hex_0d.Def_Formalism_PeriodIntegrals_FockDegreeTwoParts
import Definitions.hex_81.hex_2f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FockDegreeOne_OmEDiagMonomial
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open FockH1Action
open PI PI.FockOneDegW PI.FockOneDegW.Diag

theorem PI.FockOneDegW.Diag.omE_diag_monomial {p q r s : ℕ} (l : Ln p q r s) (α : Ln p q r s →₀ ℕ) :
    omE l l (MvPolynomial.monomial α (1 : ℂ)) =
      ((lw l α : ℚ) : ℂ) • MvPolynomial.monomial α (1 : ℂ) := by sorry
