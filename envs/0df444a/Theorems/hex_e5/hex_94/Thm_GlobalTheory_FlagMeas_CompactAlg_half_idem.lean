-- Prove2me | Theorems.hex_e5.hex_94.Thm_GlobalTheory_FlagMeas_CompactAlg_half_idem
-- name    : GlobalTheory.FlagMeas.CompactAlg.half_idem
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T23:24:31.819132+00:00
-- url     : https://prove2.me/theorems/e59444e8-dd10-5cfd-8fcd-95084b2af555
-- title:
--   Compact Alg: half idem
-- statement:
--   The Compact Alg construction uses the half idem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsAlgebrasMaxCompactAndLeviInter.lean#L216-L224
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsAlgebrasMaxCompactAndLeviInter.lean#L216-L224

import Mathlib
import Definitions.hex_ac.hex_e1.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_SameKindIsometric
import Definitions.hex_dd.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsAlgebrasMaxCompactAndLeviInter
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas
noncomputable section
open GlobalTheory GlobalTheory.FlagMeas GlobalTheory.FlagMeas.CompactAlg
variable {n : ℕ}

theorem GlobalTheory.FlagMeas.CompactAlg.half_idem (J R : Matrix (Fin n) (Fin n) ℂ) (hJ : J * J = 1) (hJR : J * R = R * J) (hRR : R * R = R)
    (s : ℂ) (hs : s * s = 1) :
    ((1 / 2 : ℂ) • (R + s • (J * R))) * ((1 / 2 : ℂ) • (R + s • (J * R))) = (1 / 2 : ℂ) • (R + s • (J * R)) := by sorry
