-- Prove2me | Theorems.hex_ec.hex_65.Thm_Formalism_MainNotions_PlaneGram_Br_inXX_toData
-- name    : Formalism.MainNotions.PlaneGram.Br.inXX_toData
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T21:47:27.462713+00:00
-- url     : https://prove2.me/theorems/ec65e24d-dac8-5ee3-9dff-63e53c596e43
-- title:
--   Br: in XX to Data
-- statement:
--   The Br construction uses the in XX to Data property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialOrderSegments/BrData.lean#L657-L679
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialOrderSegments/BrData.lean#L657-L679

import Definitions.hex_01.hex_00.Def_Formalism_SharpRestriction_GrowthBounds_MonomialOrderSegments_BrBase
import Definitions.hex_a3.hex_6b.Def_Formalism_SharpRestriction_GrowthBounds_MonomialOrderSegments_AddMemSupportOfMemSupportCoefOut
import Definitions.hex_80.hex_c2.Def_Formalism_SharpRestriction_GrowthBounds_MonomialOrderSegments_Monomial
import Definitions.hex_02.hex_7d.Def_Formalism_SharpRestriction_GrowthBounds_MonomialOrderSegments_BrData
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.PlaneGram
open Formalism.MainNotions.PlaneGram.Br
variable {p : ℕ} {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {r J : ℕ} [NeZero J]
variable (Dt : PlaneGramData.SignedChainData p O r J)

theorem Formalism.MainNotions.PlaneGram.Br.inXX_toData [NeZero r] (F : MvPolynomial (PlaneGramData.TL J Dt.nL r × Fin r) (G.KK O)) (h : Dt.XX F) :
    (toData Dt).InXX p (rename (Prod.map (gO Dt) id) F) := by sorry
