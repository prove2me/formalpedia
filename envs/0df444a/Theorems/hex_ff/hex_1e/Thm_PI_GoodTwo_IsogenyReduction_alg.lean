-- Prove2me | Theorems.hex_ff.hex_1e.Thm_PI_GoodTwo_IsogenyReduction_alg
-- name    : PI.GoodTwo.IsogenyReduction.alg
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T02:23:27.496176+00:00
-- url     : https://prove2.me/theorems/ff1edfb4-be8d-5e11-9ff4-cc87bdddc8cb
-- title:
--   Isogeny Reduction: alg
-- statement:
--   The Isogeny Reduction construction uses the alg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/DyadicStableLattices/TwoIsogenyDiscriminantRatioCubic.lean#L10-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/DyadicStableLattices/TwoIsogenyDiscriminantRatioCubic.lean#L10-L18

import Definitions.hex_fb.hex_ee.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DyadicStableLattices_DeuringScale
import Definitions.hex_57.hex_fc.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DyadicStableLattices_TwoIsogenyDiscriminantRatioCubic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Filter Topology
open scoped ComplexConjugate
open PI PI.GoodTwo
open PI.GoodTwo.IsogenyReduction

theorem PI.GoodTwo.IsogenyReduction.alg (e g2 g3 : ℂ) (h : g3 = 4 * e ^ 3 - g2 * e) (hd : g2 ^ 3 - 27 * g3 ^ 2 ≠ 0) :
    ((60 * e ^ 2 - 4 * g2) ^ 3 - 27 * (g3 + 84 * e ^ 3 - 7 * g2 * e) ^ 2
      + 16 * (g2 ^ 3 - 27 * g3 ^ 2)) ^ 3 =
    1728 * g2 ^ 3 / (g2 ^ 3 - 27 * g3 ^ 2) *
      ((60 * e ^ 2 - 4 * g2) ^ 3 - 27 * (g3 + 84 * e ^ 3 - 7 * g2 * e) ^ 2) *
      (g2 ^ 3 - 27 * g3 ^ 2) ^ 2 := by sorry
