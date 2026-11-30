-- Prove2me | Theorems.hex_e0.hex_7a.Thm_PI_GoodTwo_ChainBetweenPairs_two_tors
-- name    : PI.GoodTwo.ChainBetweenPairs.two_tors
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T22:59:30.450163+00:00
-- url     : https://prove2.me/theorems/e07aa3bc-6db5-4ee3-9b72-1239bd0ac50b
-- title:
--   Chain Between Pairs: two tors
-- statement:
--   The Chain Between Pairs construction uses the two tors property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/DyadicStableLattices/ChainPB.lean#L73-L118
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/DyadicStableLattices/ChainPB.lean#L73-L118

import Definitions.hex_71.hex_f3.Def_Formalism_PeriodIntegrals_GoodTwo
import Definitions.hex_de.hex_cf.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_MulStableIntegral
import Definitions.hex_f8.hex_c3.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DyadicStableLattices_ChainPA
import Definitions.hex_5c.hex_0f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DyadicStableLattices_ChainPB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped ComplexConjugate
open PI PI.GoodTwo PI.GoodTwo.ChainBetweenPairs
open Formalism.L2.Th1.CM (HasCMBy omegaK)
open Formalism.L2.Th1.F (scalePair MulStable)

theorem PI.GoodTwo.ChainBetweenPairs.two_tors (L : PeriodPair) (π : ℂ) (hπ : ¬ MulStable L (π / 2)) (hπL : MulStable L π)
    {u v : ℂ} (hu1 : π * u ∈ L.lattice) (hu2 : 2 * u ∈ L.lattice) (hu3 : u ∉ L.lattice)
    (hv1 : π * v ∈ L.lattice) (hv2 : 2 * v ∈ L.lattice) (hv3 : v ∉ L.lattice) :
    u - v ∈ L.lattice := by sorry
