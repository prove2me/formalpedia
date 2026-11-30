-- Prove2me | Theorems.hex_fe.hex_88.Thm_PI_UnitaryGroupMassFormula_CntFormula_DeltaC_norm_le_one_of_isIntegral_zl
-- name    : PI.UnitaryGroupMassFormula.CntFormula.DeltaC.norm_le_one_of_isIntegral_zl
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T08:27:26.730973+00:00
-- url     : https://prove2.me/theorems/fe88b4d1-5052-58e9-a5d1-c7102fe52e35
-- title:
--   Delta C: norm le one of is Integral zl
-- statement:
--   The Delta C construction uses the norm le one of is Integral zl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountingFormula/GoodRDeltaC.lean#L16-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountingFormula/GoodRDeltaC.lean#L16-L19

import Mathlib
import Definitions.hex_4c.hex_cc.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_GzNeOfTotPos
import Definitions.hex_a3.hex_13.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_GoodRDeltaB
import Definitions.hex_d2.hex_e1.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ProductFormulaHaar_BasisEApply
import Definitions.hex_6f.hex_e8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ProductFormulaHaar_DenEqOneOfForallPadicNormLeOne
import Definitions.hex_76.hex_15.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_GoodRDeltaC
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.CntFormula PI.UnitaryGroupMassFormula.CntFormula.DeltaC
open NumberField IsDedekindDomain ValuativeRel Formalism.MainNotions.S.Loc
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {sig : E →ₐ[F] E} {p : HeightOneSpectrum (𝓞 F)}

theorem PI.UnitaryGroupMassFormula.CntFormula.DeltaC.norm_le_one_of_isIntegral_zl {ℓ : ℕ} [Fact ℓ.Prime] {t : ℚ_[ℓ]} (ht : IsIntegral ℤ_[ℓ] t) :
    ‖t‖ ≤ 1 := by sorry
