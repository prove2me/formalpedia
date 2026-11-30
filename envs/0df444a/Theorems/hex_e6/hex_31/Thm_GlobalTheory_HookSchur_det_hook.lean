-- Prove2me | Theorems.hex_e6.hex_31.Thm_GlobalTheory_HookSchur_det_hook
-- name    : GlobalTheory.HookSchur.det_hook
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T10:37:12.074095+00:00
-- url     : https://prove2.me/theorems/e631b84e-e7e6-4ee9-aef7-7ce6502db73d
-- title:
--   Hook Schur: det hook
-- statement:
--   The Hook Schur construction uses the det hook property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HookDeterminantRatio.lean#L151-L187
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HookDeterminantRatio.lean#L151-L187

import Mathlib
import Definitions.hex_23.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_AltCoeffRho
import Definitions.hex_f0.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HookDeterminantRatio
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset GlobalTheory.FlagHook Formalism.DegreeFormula
open GlobalTheory GlobalTheory.HookSchur
variable {R : Type} [CommRing R] (x : ℕ → R)

theorem GlobalTheory.HookSchur.det_hook (N k r : ℕ) (hr : r < k) (hk : k ≤ N) :
    Matrix.det (Matrix.of fun i c : Fin N => x i ^ hookRho N k r c) =
      hs x N (k - r) r * Matrix.det (Matrix.of fun i c : Fin N => x i ^ rho N c) := by sorry
