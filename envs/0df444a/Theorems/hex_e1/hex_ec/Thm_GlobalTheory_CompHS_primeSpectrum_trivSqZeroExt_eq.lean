-- Prove2me | Theorems.hex_e1.hex_ec.Thm_GlobalTheory_CompHS_primeSpectrum_trivSqZeroExt_eq
-- name    : GlobalTheory.CompHS.primeSpectrum_trivSqZeroExt_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T01:03:59.028981+00:00
-- url     : https://prove2.me/theorems/e1ec20e5-9ab2-5bf5-92ac-d4101a6a7e7d
-- title:
--   Comp HS: prime Spectrum triv Sq Zero Ext eq
-- statement:
--   The Comp HS construction uses the prime Spectrum triv Sq Zero Ext eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SndEvalPtDir.lean#L13-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SndEvalPtDir.lean#L13-L25

import Mathlib
import Definitions.hex_f3.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrimeSpectrumDualNumberEq
import Definitions.hex_d6.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SndEvalPtDir
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Limits NumberField ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.CechPic GlobalTheory.Vanishing GlobalTheory.CompHS GlobalTheory.TangentOrigin
open GlobalTheory.FlagMod
open GlobalTheory.FlagTan (dimFlag)
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompHS

theorem GlobalTheory.CompHS.primeSpectrum_trivSqZeroExt_eq {L M : Type} [Field L] [AddCommGroup M] [Module L M] [Module Lᵐᵒᵖ M]
    [IsCentralScalar L M] (x y : PrimeSpectrum (TrivSqZeroExt L M)) : x = y := by sorry
