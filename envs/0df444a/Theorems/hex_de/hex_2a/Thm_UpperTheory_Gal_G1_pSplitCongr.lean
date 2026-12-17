-- Prove2me | Theorems.hex_de.hex_2a.Thm_UpperTheory_Gal_G1_pSplitCongr
-- name    : UpperTheory.Gal.G1.pSplitCongr
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T16:13:57.201984+00:00
-- url     : https://prove2.me/theorems/de2a1466-08a2-55ea-9651-c1001c9d1419
-- title:
--   G1: p Split Congr
-- statement:
--   The G1 construction uses the p Split Congr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/PAdicHensel/PSplitCongr.lean#L57-L122
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/PAdicHensel/PSplitCongr.lean#L57-L122

import Mathlib
import Definitions.hex_7b.hex_bd.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_PAdicHensel_PadicUnitNorm
import Definitions.hex_48.hex_34.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_PAdicHensel_PSplitCongr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix GlobalTheory.UPel.HT GlobalTheory.LKTrip GlobalTheory.LKMid GlobalTheory.LKDef GlobalTheory.CuspRep GlobalTheory.UnitaryBC UpperTheory.Gal.W2.Seed UpperTheory.Gal.G1
open scoped TensorProduct

theorem UpperTheory.Gal.G1.pSplitCongr :
    SplitCongr := by sorry
