-- Prove2me | Theorems.hex_f2.hex_15.Thm_PositivityTheory_ThKR_Sieg_Heis_inv_def
-- name    : PositivityTheory.ThKR.Sieg.Heis.inv_def
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-25T14:00:48.03774+00:00
-- url     : https://prove2.me/theorems/f215a65e-994b-53c4-8357-8654034d73b9
-- title:
--   Heis: inv def
-- statement:
--   The Heis construction uses the inv def property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/Reductions/SiegelHaar.lean#L53-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/Reductions/SiegelHaar.lean#L53-L53

import Mathlib
import Definitions.hex_d3.hex_01.Def_Formalism_UnipotentAdelicQuotients_HaarProductClosedCompact
import Definitions.hex_8f.hex_83.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HaarProductClosedCompactHolds
import Definitions.hex_97.hex_ac.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_SmulNn
import Definitions.hex_60.hex_18.Def_Development_WeilBound_ThetaLifts_Reductions_SiegelHaar
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open MeasureTheory MeasureTheory.Measure Topology Set
open scoped NNReal ENNReal Pointwise
open PositivityTheory PositivityTheory.ThKR PositivityTheory.ThKR.Sieg
variable {A B : Type} [AddCommGroup A] [AddCommGroup B]
variable (β : A →+ A →+ B)

theorem PositivityTheory.ThKR.Sieg.Heis.inv_def (x : Heis β) : x⁻¹ = (-x.1, -x.2 + β x.1 x.1) := by sorry
