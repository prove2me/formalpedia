-- Prove2me | Theorems.hex_e2.hex_cd.Thm_P2M_LateralTheory_KummerTheory_DZ_ev_zero__1eb317653854
-- name    : P2M_LateralTheory_KummerTheory_DZ_ev_zero__1eb317653854
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T19:44:18.871031+00:00
-- url     : https://prove2.me/theorems/e2cdfdf0-f544-5adb-9b7b-38474ee908ef
-- title:
--   P2 M Lateral Theory Kummer Theory DZ ev zero  1eb317653854: P2 M Lateral Theory Kummer Theory DZ ev zero  1eb317653854
-- statement:
--   The P2 M Lateral Theory Kummer Theory DZ ev zero  1eb317653854 construction uses the P2 M Lateral Theory Kummer Theory DZ ev zero  1eb317653854 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/DictZeroPf.lean#L11-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/DictZeroPf.lean#L11-L15

import Definitions.hex_1b.hex_f6.Def_Development_EtaleCohomology_KummerTheory_DictPf
import Definitions.hex_26.hex_9f.Def_Development_EtaleCohomology_KummerTheory_CupAWCutEv
import Definitions.hex_30.hex_78.Def_Development_EtaleCohomology_TateTwists_EtaleChainCochainExistsOfEvalData
import Definitions.hex_c7.hex_f0.Def_Development_EtaleCohomology_TateTwists_EtaleSimplicialCochainExistsFromNaturalSections
import Definitions.hex_60.hex_82.Def_Development_EtaleCohomology_KummerTheory_DictZeroPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory LateralTheory.KummerTheory LateralTheory.KummerTheory.DZ

theorem P2M_LateralTheory_KummerTheory_DZ_ev_zero__1eb317653854 (R : Type) [CommRing R] {E : Spc} {I : Cx R} {n : ℤ} p s h U x :
    ev (0 : Cochain ((chains R).obj E) I n) p s h U x = 0 := by sorry

alias «LateralTheory».«KummerTheory».«DZ».«ev_zero'» := P2M_LateralTheory_KummerTheory_DZ_ev_zero__1eb317653854
