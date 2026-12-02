-- Prove2me | Theorems.hex_e5.hex_0e.Thm_GroundTheory_Global_RationalSymbol_compactSpace_gal_maxCyclotomic
-- name    : GroundTheory.Global.RationalSymbol.compactSpace_gal_maxCyclotomic
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-02T10:37:36.095894+00:00
-- url     : https://prove2.me/theorems/e50e000d-2351-5329-879b-812aaa6d5936
-- title:
--   Rational Symbol: compact Space gal max Cyclotomic
-- statement:
--   The Rational Symbol construction uses the compact Space gal max Cyclotomic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/NormResidueSymbol/RationalContinuous.lean#L139-L140
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/NormResidueSymbol/RationalContinuous.lean#L139-L140

import Mathlib
import Definitions.hex_49.hex_8f.Def_GroundTheory_GlobalFields_NormResidueSymbol_Rational
import Definitions.hex_33.hex_15.Def_GroundTheory_GlobalFields_NormResidueSymbol_RationalContinuous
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
open IsDedekindDomain NumberField IdeleGroup IntermediateField Topology
open scoped GroundTheory.LocalField.Abstract
noncomputable section
open GroundTheory.Global.RationalSymbol
open _root_.GroundTheory.Global.Cyclotomic GroundTheory.LocalField.Abstract
local notation "ℚ̄" => AlgebraicClosure ℚ

theorem GroundTheory.Global.RationalSymbol.compactSpace_gal_maxCyclotomic : CompactSpace Gal(maxCyclotomic/ℚ) := by sorry
