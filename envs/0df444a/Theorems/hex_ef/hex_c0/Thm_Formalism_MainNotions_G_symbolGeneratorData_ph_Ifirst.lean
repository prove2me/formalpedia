-- Prove2me | Theorems.hex_ef.hex_c0.Thm_Formalism_MainNotions_G_symbolGeneratorData_ph_Ifirst
-- name    : Formalism.MainNotions.G.symbolGeneratorData.ph_Ifirst
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T20:20:51.929261+00:00
-- url     : https://prove2.me/theorems/efc00985-8d08-5df3-9941-eec329b00395
-- title:
--   symbol Generator Data: ph Ifirst
-- statement:
--   The symbol Generator Data construction uses the ph Ifirst property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PathWeight/SymbolGeneratorData.lean#L136-L140
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PathWeight/SymbolGeneratorData.lean#L136-L140

import Definitions.hex_41.hex_30.Def_Formalism_SharpRestriction_GrowthBounds_PathWeight_PhProdShift
import Definitions.hex_ee.hex_1a.Def_Formalism_SharpRestriction_GrowthBounds_PathWeight_SymbolGeneratorData
import Theorems.hex_5f.hex_fb.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_first_columns_card

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.symbolGeneratorData
open Formalism.MainNotions.G Formalism.MainNotions.SourceCleaning Formalism.MainNotions.G.WittFrameLocaliserOrders
variable {p n' r K : ℕ} [Fact p.Prime] [NeZero n'] [NeZero r] [NeZero K] {O : Type} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [Algebra (WF p n') O] (X : Ctx p n' r K O)
local notation "AA" => MvPolynomial (TV n' (r + K)) O
local notation "PP" => MvPolynomial (TV n' (r + K)) (KK O)

theorem Formalism.MainNotions.G.symbolGeneratorData.ph_Ifirst (i : Fin r) :
    (Ifirst r (r + K)).orderEmbOfFin (first_columns_card X.hH.2.2.1) i = Fin.castLE X.hH.2.2.1 i := by sorry
