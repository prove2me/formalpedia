-- Prove2me | Theorems.hex_f2.hex_a6.Thm_PI_SchurPlaces_LeviLA_U_X
-- name    : PI.SchurPlaces.LeviLA.U_X
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T04:58:08.837779+00:00
-- url     : https://prove2.me/theorems/f2a65c6d-be61-4fea-8845-213e1a77b563
-- title:
--   Levi LA: U X
-- statement:
--   The Levi LA construction uses the U X property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/HermitianCombinationZ.lean#L225-L238
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/HermitianCombinationZ.lean#L225-L238

import Mathlib
import Definitions.hex_74.hex_1b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHDef
import Definitions.hex_4b.hex_aa.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_HermitianCombinationZ
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset
open scoped ComplexConjugate
open PI PI.SchurPlaces PI.SchurPlaces.LeviLA
open Formalism.L2.SG.HidaSetting
variable {n : ℕ} (ε : Fin n → Bool)
variable {r k : ℕ}
variable {ε} {e f : Fin r → Fin n → ℂ} {z : Fin n → ℂ} {w : Fin k → Fin n → ℂ}
variable (U : (Matrix (Fin n) (Fin n) ℂ)ˣ)

theorem PI.SchurPlaces.LeviLA.U_X (hS : InS e z (U : Matrix (Fin n) (Fin n) ℂ)) {x : Fin n → ℂ} (hx : x ∈ Xs e) :
    (U : Matrix (Fin n) (Fin n) ℂ) *ᵥ x ∈ Xs e := by sorry
