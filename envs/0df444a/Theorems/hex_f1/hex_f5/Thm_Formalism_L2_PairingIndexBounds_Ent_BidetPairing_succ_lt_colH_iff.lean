-- Prove2me | Theorems.hex_f1.hex_f5.Thm_Formalism_L2_PairingIndexBounds_Ent_BidetPairing_succ_lt_colH_iff
-- name    : Formalism.L2.PairingIndexBounds.Ent.BidetPairing.succ_lt_colH_iff
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T18:23:32.52679+00:00
-- url     : https://prove2.me/theorems/f1f5332b-92ae-54a7-bf2a-074afe983f1f
-- title:
--   Bidet Pairing: succ lt col H iff
-- statement:
--   The Bidet Pairing construction uses the succ lt col H iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/RowActionCoefficients/AdmissibleInterpolation/EvalIdFrameRowAct.lean#L51-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/RowActionCoefficients/AdmissibleInterpolation/EvalIdFrameRowAct.lean#L51-L58

import Definitions.hex_24.hex_2e.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_WeylComplementInDetCoeffSpan
import Definitions.hex_36.hex_63.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_AdmissibleInterpolation_EvalIdFrameRowAct
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.PairingIndexBounds Formalism.L2.PairingIndexBounds.Ent
open Formalism.GradedWeylDivisibility Formalism.L2.G.Model.TS Formalism.L2.G.Pend
open Formalism.L2.PairingIndexBounds.Ent.BidetPairing
variable {n : ℕ} {ν : Fin n → ℕ}

theorem Formalism.L2.PairingIndexBounds.Ent.BidetPairing.succ_lt_colH_iff (hν : Antitone ν) (k : ℕ) (s : Fin n) : s.val + 1 < colH ν k ↔ k < nuNext ν s := by sorry
