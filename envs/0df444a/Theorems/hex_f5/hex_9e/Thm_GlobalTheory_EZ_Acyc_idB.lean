-- Prove2me | Theorems.hex_f5.hex_9e.Thm_GlobalTheory_EZ_Acyc_idB
-- name    : GlobalTheory.EZ.Acyc.idB
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T19:43:39.207917+00:00
-- url     : https://prove2.me/theorems/f59e322d-9d77-53f7-bafe-0781fed64bab
-- title:
--   Acyc: id B
-- statement:
--   The Acyc construction uses the id B property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BisimplicialOperatorChainsAcyclicPositiveDegree.lean#L131-L140
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BisimplicialOperatorChainsAcyclicPositiveDegree.lean#L131-L140

import Mathlib
import Definitions.hex_13.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasTotalBiChains
import Definitions.hex_ed.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AwOCommD
import Definitions.hex_e6.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BisimplicialOperatorChainsAcyclicPositiveDegree
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits Opposite AlgebraicTopology GlobalTheory.EZ
noncomputable section
open GlobalTheory GlobalTheory.EZ GlobalTheory.EZ.Acyc
open GlobalTheory.EZ.AWChain

theorem GlobalTheory.EZ.Acyc.idB {a b p q : ℕ} (f : bo a b ⟶ bo p (q + 1)) :
    H1 f ≫ dT (p + 1) (q + 1) (p + 1) q = -H1 (f ≫ dT p (q + 1) p q) := by sorry
