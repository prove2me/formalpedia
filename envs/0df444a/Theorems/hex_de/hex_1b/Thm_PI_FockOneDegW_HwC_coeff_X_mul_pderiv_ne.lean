-- Prove2me | Theorems.hex_de.hex_1b.Thm_PI_FockOneDegW_HwC_coeff_X_mul_pderiv_ne
-- name    : PI.FockOneDegW.HwC.coeff_X_mul_pderiv_ne
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-25T05:33:16.811936+00:00
-- url     : https://prove2.me/theorems/de1b7ace-10d4-5e3e-9522-89814c55e9a0
-- title:
--   Hw C: coeff X mul pderiv ne
-- statement:
--   The Hw C construction uses the coeff X mul pderiv ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/FockDegreeOne/CoeffXMulPderivSelf.lean#L32-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/FockDegreeOne/CoeffXMulPderivSelf.lean#L32-L46

import Definitions.hex_8a.hex_1f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FockDegreeOne_FockOperatorsKernel
import Definitions.hex_76.hex_43.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FockDegreeOne_RedDefs
import Definitions.hex_25.hex_c7.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FockDegreeOne_CoeffXMulPderivSelf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix FockH1Action MvPolynomial
open PI PI.FockOneDegW PI.FockOneDegW.HwC

theorem PI.FockOneDegW.HwC.coeff_X_mul_pderiv_ne {σ : Type*} (l l' : σ) (P : MvPolynomial σ ℂ) (γ : σ →₀ ℕ)
    (h : coeff γ (X l * pderiv l' P) ≠ 0) :
    ∃ β ∈ P.support, β + Finsupp.single l 1 = γ + Finsupp.single l' 1 := by sorry
