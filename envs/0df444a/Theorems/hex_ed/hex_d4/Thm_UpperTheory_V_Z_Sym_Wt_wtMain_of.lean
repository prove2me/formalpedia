-- Prove2me | Theorems.hex_ed.hex_d4.Thm_UpperTheory_V_Z_Sym_Wt_wtMain_of
-- name    : UpperTheory.V.Z.Sym.Wt.wtMain_of
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T18:06:24.494508+00:00
-- url     : https://prove2.me/theorems/edd45876-0c58-5db8-bfeb-ea0449f29f0e
-- title:
--   Wt: wt Main of
-- statement:
--   The Wt construction uses the wt Main of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/SymmetricPowerTransfer/WeightTraceProducts/WeightDeterminantTwists/MainOf.lean#L22-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/SymmetricPowerTransfer/WeightTraceProducts/WeightDeterminantTwists/MainOf.lean#L22-L94

import Definitions.hex_9d.hex_05.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_WeightTraceProducts_ThFacts
import Definitions.hex_76.hex_d5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_WeightTraceProducts_WeightDeterminantTwists_MainOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
open UpperTheory UpperTheory.V UpperTheory.V.Z UpperTheory.V.Z.Sym UpperTheory.V.Z.Sym.Wt

theorem UpperTheory.V.Z.Sym.Wt.wtMain_of (h1 : FinMH) (h2 : ThFacts) (h3 : TwineC) (h4 : TrDC) (h5 : Scalars) (h6 : HqKappa) : WtMain := by sorry
