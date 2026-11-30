-- Prove2me | Theorems.hex_ef.hex_97.Thm_Formalism_MainNotions_LevelRaisingOperators_Setup_nabs_fe
-- name    : Formalism.MainNotions.LevelRaisingOperators.Setup.nabs_fe
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T20:16:57.91497+00:00
-- url     : https://prove2.me/theorems/ef971a2c-e1f3-518d-a8e0-c78a6bc95abb
-- title:
--   Setup: nabs fe
-- statement:
--   The Setup construction uses the nabs fe property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/LevelRaisingOperators.lean#L1239-L1253
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/LevelRaisingOperators.lean#L1239-L1253

import Definitions.hex_07.hex_8d.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_WRWeyl
import Definitions.hex_6c.hex_9b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleGD
import Definitions.hex_66.hex_df.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleSS
import Definitions.hex_2e.hex_49.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleInv
import Definitions.hex_35.hex_35.Def_Formalism_FormalDegreeBessel_FinalIO
import Definitions.hex_5e.hex_fa.Def_Formalism_FormalDegreeBessel_FinalBF
import Definitions.hex_06.hex_f8.Def_Formalism_SharpRestriction_CuspSpanNormBounds_ChoiceOfModulusAndDiscriminant
import Definitions.hex_96.hex_d1.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RadialRules
import Definitions.hex_ce.hex_d9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LevelRaisingOperators
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped ContDiff Topology
open Filter
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LevelRaisingOperators
open Formalism.QuantumDeterminants Formalism.QuantumDeterminants.WirtingerDerivatives Formalism.MainNotions.S.LevR
open Formalism.MainNotions.LevelRaisingOperators.Setup
variable {r : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (S : Setup r E)
open Formalism.FourierDecayAlt.R

theorem Formalism.MainNotions.LevelRaisingOperators.Setup.nabs_fe {e : (Fin (r + 1) → ℂ) → E →L[ℂ] E} (he : ContDiffOn ℝ ∞ e S.U) {κ : (Fin (r + 1) → ℂ) → ℂ}
    {K : S.Rg} (hK : IsMul K κ)
    (cov : ∀ x ∈ S.U, -wirtBar (Fin.last r) e x + (S.hs x).comp (e x) - (e x).comp (S.hs x) = κ x • e x) :
    S.nabs * fe S.U e = fe S.U e * S.nabs + K * fe S.U e := by sorry
