-- Prove2me | Theorems.hex_dc.hex_0e.Thm_GroundTheory_Global_CyclotomicSymbol_agreesOn_cycSymbol_iff
-- name    : GroundTheory.Global.CyclotomicSymbol.agreesOn_cycSymbol_iff
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T08:10:41.57467+00:00
-- url     : https://prove2.me/theorems/dc0e7065-0d13-5681-9817-2d860fc0c382
-- title:
--   Cyclotomic Symbol: agrees On cyc Symbol iff
-- statement:
--   The Cyclotomic Symbol construction uses the agrees On cyc Symbol iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/NormResidueSymbol/CyclotomicImage.lean#L117-L120
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/NormResidueSymbol/CyclotomicImage.lean#L117-L120

import Mathlib
import Definitions.hex_87.hex_11.Def_GroundTheory_GlobalFields_NormResidueSymbol_CyclotomicCompositum
import Definitions.hex_75.hex_83.Def_GroundTheory_GlobalFields_IdeleGroups_NormOneCompact
import Definitions.hex_85.hex_5e.Def_GroundTheory_GlobalFields_CyclotomicCharacters_Degree
import Definitions.hex_33.hex_15.Def_GroundTheory_GlobalFields_NormResidueSymbol_RationalContinuous
import Definitions.hex_23.hex_d9.Def_GroundTheory_GlobalFields_NormResidueSymbol_CyclotomicImage
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
open NumberField IntermediateField IdeleGroup
open scoped GroundTheory.LocalField.Abstract
local notation "ℚ̄" => AlgebraicClosure ℚ
noncomputable section
open GroundTheory.Global.CyclotomicSymbol
open FiniteSubfield RationalSymbol _root_.GroundTheory.Global.Cyclotomic
variable (K : FiniteSubfield)

theorem GroundTheory.Global.CyclotomicSymbol.agreesOn_cycSymbol_iff (m : ℕ+) (g : ℚ̄ ≃ₐ[ℚ] ℚ̄) (c : IdeleClassGroup K.1) :
    AgreesOn m g (cycSymbol K c) ↔ g.restrictNormal (rootsOfUnityField m) = layerSymbol K m c := by sorry
