-- Prove2me | Theorems.hex_ec.hex_d6.Thm_GlobalTheory_ThetaGLSub_SumProper_mk_om
-- name    : GlobalTheory.ThetaGLSub.SumProper.mk_om
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T20:49:58.094153+00:00
-- url     : https://prove2.me/theorems/ecd65c85-49c0-58ce-b727-0ad4b93f745d
-- title:
--   Sum Proper: mk om
-- statement:
--   The Sum Proper construction uses the mk om property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ThetaSubmoduleSupNeTop.lean#L61-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ThetaSubmoduleSupNeTop.lean#L61-L74

import Mathlib
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_95.hex_45.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__HypothesesAbsDet_6833bb21ab80e2a5
import Definitions.hex_ad.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsSubAug
import Definitions.hex_81.hex_32.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaSubmoduleChainBoundedStatement
import Definitions.hex_cb.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EventuallyCompSideMulEq
import Definitions.hex_cc.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaSubmoduleSupNeTop
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.ThetaGL GlobalTheory.ThetaGLSub
open scoped TensorProduct
open GlobalTheory GlobalTheory.ThetaGLSub GlobalTheory.ThetaGLSub.SumProper
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {n m : ℕ}
variable {χ : GL (Fin n) k →* ℂˣ}

theorem GlobalTheory.ThetaGLSub.SumProper.mk_om {M : Submodule ℂ (Matrix (Fin n) (Fin m) k → ℂ)} (hM : IsSub χ M) (g : GL (Fin m) k)
    (h : GL (Fin n) k) (Φ Φ' : SB (Matrix (Fin n) (Fin m) k))
    (hΦ : (Φ' : Matrix (Fin n) (Fin m) k → ℂ) = om 1 g h Φ) :
    (res M).mkQ Φ' = (χ h : ℂ) • rhoQ M hM.2.2 g ((res M).mkQ Φ) := by sorry
