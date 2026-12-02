-- Prove2me | Theorems.hex_eb.hex_ae.Thm_GlobalTheory_Dict_ColVac_trace_mul_unitary
-- name    : GlobalTheory.Dict.ColVac.trace_mul_unitary
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-02T12:25:35.524866+00:00
-- url     : https://prove2.me/theorems/ebae990a-e9fe-5ba4-8d48-4676752f5f89
-- title:
--   Col Vac: trace mul unitary
-- statement:
--   The Col Vac construction uses the trace mul unitary property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/ThetaVacuumUnitaryColumnChangeUnitFactor.lean#L70-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/ThetaVacuumUnitaryColumnChangeUnitFactor.lean#L70-L78

import Mathlib
import Definitions.hex_9a.hex_38.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsStabForm
import Definitions.hex_6f.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_DoubledVacuumEqHermitianCharacter
import Definitions.hex_35.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_DoubledHermitianTestFunctionSpec
import Definitions.hex_ec.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_TensorLatticeVacuaExistUnique
import Definitions.hex_d3.hex_63.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ThetaVacuumUnitaryColumnChangeUnitFactor
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr
open ReciprocityTheory.ChartRestriction.G.Geo.Tor hiding Level
open GlobalTheory.SW hiding Level
open Formalism.L2.Pj Formalism.L2.PjFree
open scoped ComplexConjugate Classical
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Dict
open GlobalTheory GlobalTheory.Dict GlobalTheory.Dict.ColVac
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r g n : ℕ}

theorem GlobalTheory.Dict.ColVac.trace_mul_unitary {h : Matrix (Fin n) (Fin n) E} (hu : ccT h * h = 1)
    (β : Matrix (Fin r) (Fin r) E) (y : Matrix (Fin n) (Fin r) E) :
    (h * y * β * ccT (h * y)).trace = (y * β * ccT y).trace := by sorry
