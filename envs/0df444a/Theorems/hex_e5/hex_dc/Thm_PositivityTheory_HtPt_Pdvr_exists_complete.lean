-- Prove2me | Theorems.hex_e5.hex_dc.Thm_PositivityTheory_HtPt_Pdvr_exists_complete
-- name    : PositivityTheory.HtPt.Pdvr.exists_complete
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T23:36:05.037106+00:00
-- url     : https://prove2.me/theorems/e5dc7f40-0c2f-4b76-a58f-fa6592102aa2
-- title:
--   Pdvr: exists complete
-- statement:
--   The Pdvr construction uses the exists complete property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/PdvrExt.lean#L93-L163
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/PdvrExt.lean#L93-L163

import Mathlib
import Definitions.hex_57.hex_4f.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_PdvrExt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Pdvr
open Polynomial IsLocalRing

theorem PositivityTheory.HtPt.Pdvr.exists_complete (V : Type) [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] :
    ∃ (R : Type) (_ : CommRing R) (_ : IsDomain R) (_ : IsDiscreteValuationRing R)
      (f : V →+* R) (_ : IsLocalHom f), IsAdicComplete (maximalIdeal R) R ∧
      Function.Injective f := by sorry
