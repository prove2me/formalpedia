-- Prove2me | Theorems.hex_e2.hex_35.Thm_PI_PoleLengthCount_algebraMap_Op_mul
-- name    : PI.PoleLengthCount.algebraMap_Op_mul
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T15:37:50.297451+00:00
-- url     : https://prove2.me/theorems/e2358b93-4cf9-591c-bcfa-83352c14bfc1
-- title:
--   Pole Length Count: algebra Map Op mul
-- statement:
--   The Pole Length Count construction uses the algebra Map Op mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/PoleLengthBound/RestrictedDerivativeLinear.lean#L11-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/PoleLengthBound/RestrictedDerivativeLinear.lean#L11-L15

import Definitions.hex_bc.hex_14.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PoleLengthBound_Vanish
import Definitions.hex_e4.hex_fa.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PoleLengthBound_RestrictedDerivativeLinear
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions NumberField IsDedekindDomain Module Formalism.MainNotions.Gaps.EtaleWeightGaps Finset.HasAntidiagonal
open PI PI.PoleLengthCount
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ} {X : PJ D B P j} {ka wL wF : WeightFamilies.Wt D j}

theorem PI.PoleLengthCount.algebraMap_Op_mul {N : ℕ} (la : HeightOneSpectrum (𝓞 B.KO)) (w : Fin N → B.Cusp j wL) (a : Op X la N)
    (y : Lw X la w) :
    algebraMap (Rp X la N) (Lw X la w) (algebraMap (Op X la N) (Rp X la N) a) * y =
      algebraMap (Op X la N) (Kp X la N) a • y := by sorry
