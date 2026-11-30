-- Prove2me | Theorems.hex_fa.hex_b7.Thm_GlobalTheory_MomDual_hf_conj
-- name    : GlobalTheory.MomDual.hf_conj
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T12:55:54.051295+00:00
-- url     : https://prove2.me/theorems/fab7785f-4e48-4904-93b5-0b5ab8e0740d
-- title:
--   Mom Dual: hf conj
-- statement:
--   The Mom Dual construction uses the hf conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ExistsDualBasisOfUnimodularLatticeAtPrime.lean#L42-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ExistsDualBasisOfUnimodularLatticeAtPrime.lean#L42-L50

import Mathlib
import Definitions.hex_08.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LatIntZero
import Definitions.hex_1b.hex_aa.Def_Formalism_LocalToGlobal_KernelLattices_DeterminantCokernelCount_CokernelIndexFactors_StatementB
import Definitions.hex_41.hex_50.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsDualBasisOfUnimodularLatticeAtPrime
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.MomN Formalism.L2.Ker.JMB
open scoped ComplexConjugate ComplexOrder
noncomputable section
open GlobalTheory GlobalTheory.MomDual
variable {g : ℕ}

theorem GlobalTheory.MomDual.hf_conj {Hm : Matrix (Fin g) (Fin g) ℂ} (hH : Hm.IsHermitian) (z w : Fin g → ℂ) :
    hf Hm w z = conj (hf Hm z w) := by sorry
