-- Prove2me | Theorems.hex_f9.hex_69.Thm_GlobalTheory_ThetaGLRank_rkSub_succ_n
-- name    : GlobalTheory.ThetaGLRank.rkSub_succ_n
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T16:47:34.381232+00:00
-- url     : https://prove2.me/theorems/f96919c4-dedf-5608-92bf-5dc33d07f4ba
-- title:
--   Theta GLRank: rk Sub succ n
-- statement:
--   The Theta GLRank construction uses the rk Sub succ n property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/RkSubSuccLe.lean#L31-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/RkSubSuccLe.lean#L31-L35

import Mathlib
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_95.hex_45.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__HypothesesAbsDet_6833bb21ab80e2a5
import Definitions.hex_ad.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsSubAug
import Definitions.hex_b7.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RkSubSuccLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.SplitWeil GlobalTheory.ThetaGLSub
open GlobalTheory GlobalTheory.ThetaGLRank
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {n m : ℕ}

theorem GlobalTheory.ThetaGLRank.rkSub_succ_n : rkSub k n m (n + 1) = ⊥ := by sorry
