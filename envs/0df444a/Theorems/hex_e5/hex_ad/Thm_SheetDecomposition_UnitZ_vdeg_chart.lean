-- Prove2me | Theorems.hex_e5.hex_ad.Thm_SheetDecomposition_UnitZ_vdeg_chart
-- name    : SheetDecomposition.UnitZ.vdeg_chart
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T15:17:19.96888+00:00
-- url     : https://prove2.me/theorems/e5adab9f-7e09-5f96-8442-5b83c5c0145a
-- title:
--   Unit Z: vdeg chart
-- statement:
--   The Unit Z construction uses the vdeg chart property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/VolumeEquality/DegPushUnit.lean#L243-L258
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/VolumeEquality/DegPushUnit.lean#L243-L258

import Definitions.hex_d3.hex_02.Def_Development_WeilBound_CoreStatements_VolumeEquality_DegPushDefs
import Definitions.hex_c3.hex_c5.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PDivCycleMul
import Definitions.hex_48.hex_f8.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_Cartier
import Definitions.hex_60.hex_6c.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PGenericProjClosureDivisor
import Definitions.hex_76.hex_94.Def_GroundTheory_HeightsAndTheta_Heights_FieldsOfNumbers_Assembly
import Definitions.hex_c4.hex_a9.Def_Development_WeilBound_CoreStatements_VolumeEquality_DegPushUnit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open SheetDecomposition
open MvPolynomial GroundTheory.Heights₂.Heights.NumbersDVR
open SheetDecomposition.UnitZ
variable {k : Type} [Field k] {Ω : Type} [Field Ω] [Algebra k Ω] {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type}
  [∀ b, Fintype (ι b)]
omit [DecidableEq K]

theorem SheetDecomposition.UnitZ.vdeg_chart (O : ValuationSubring Ω) (y : (Σ b, ι b) → Ω) (c : ∀ b, ι b) (hc : ∀ b, y ⟨b, c b⟩ ≠ 0)
    (h : ∀ b i, y ⟨b, i⟩ / y ⟨b, c b⟩ ∈ O) (a : K → ℤ) : vdeg O y a = O.valuation (∏ b, y ⟨b, c b⟩ ^ a b) := by sorry
