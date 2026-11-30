-- Prove2me | Theorems.hex_fc.hex_25.Thm_GroundTheory_LocalField_inducedFun_eq_indFun
-- name    : GroundTheory.LocalField.inducedFun_eq_indFun
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T12:32:55.015458+00:00
-- url     : https://prove2.me/theorems/fc2525f5-ed79-5853-a2f7-c4dd20a4a214
-- title:
--   Local Field: induced Fun eq ind Fun
-- statement:
--   The Local Field construction uses the induced Fun eq ind Fun property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/ArtinConductorIrreducible.lean#L58-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/ArtinConductorIrreducible.lean#L58-L61

import Mathlib
import Definitions.hex_59.hex_2f.Def_GroundTheory_LocalFields_ArtinConductorInduced
import Definitions.hex_1e.hex_06.Def_GroundTheory_LocalFields_BrauerInductionInduced
import Definitions.hex_bf.hex_8e.Def_GroundTheory_LocalFields_ArtinConductorIrreducible
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.LocalField
open ValuativeRel Module Representation
variable {K L : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  [Algebra K L] [ValuativeExtension K L] [FiniteDimensional K L]
variable (M : IntermediateField K L)
omit [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] [ValuativeRel L]
  [TopologicalSpace L] [IsNonarchimedeanLocalField L] [ValuativeExtension K L]

theorem GroundTheory.LocalField.inducedFun_eq_indFun (ψ : (L ≃ₐ[M] L) → ℂ) :
    inducedFun ψ = indFun (AlgEquiv.restrictScalarsHom K) ψ := by sorry
