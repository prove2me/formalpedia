-- Prove2me | Theorems.hex_e0.hex_4f.Thm_Formalism_IndefR_Eqv_KerDiag_bumpQ_contDiff
-- name    : Formalism.IndefR.Eqv.KerDiag.bumpQ_contDiff
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T21:57:18.230888+00:00
-- url     : https://prove2.me/theorems/e04f9362-f7d4-5465-8bbd-b61db22ac4ad
-- title:
--   Ker Diag: bump Q cont Diff
-- statement:
--   The Ker Diag construction uses the bump Q cont Diff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/LevelTypeEquivalence/ApproxId.lean#L46-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/LevelTypeEquivalence/ApproxId.lean#L46-L47

import Definitions.hex_18.hex_5f.Def_Formalism_LocalToGlobal_IndefiniteReal_GvPairOfOrbitDerivCont
import Definitions.hex_c6.hex_53.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_ApproxId
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Metric Topology
open scoped ContDiff
open Formalism Formalism.IndefR Formalism.IndefR.Eqv Formalism.IndefR.Eqv.KerDiag
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ}

theorem Formalism.IndefR.Eqv.KerDiag.bumpQ_contDiff (r : ℝ) : ContDiff ℝ ∞ (bumpQ (n := n) r) := by sorry
