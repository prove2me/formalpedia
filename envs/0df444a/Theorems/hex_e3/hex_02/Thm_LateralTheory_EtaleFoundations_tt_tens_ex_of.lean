-- Prove2me | Theorems.hex_e3.hex_02.Thm_LateralTheory_EtaleFoundations_tt_tens_ex_of
-- name    : LateralTheory.EtaleFoundations.tt_tens_ex_of
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T19:37:26.624282+00:00
-- url     : https://prove2.me/theorems/e302e289-fb92-54c9-87b6-acdfb0f451ae
-- title:
--   Etale Foundations: tt tens ex of
-- statement:
--   The Etale Foundations construction uses the tt tens ex of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/TtTensExPf.lean#L24-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/TtTensExPf.lean#L24-L27

import Definitions.hex_67.hex_aa.Def_Development_EtaleCohomology_TateTwists_EtaleTensorTwistedResolutionOfExistenceBoundAndS
import Definitions.hex_f2.hex_53.Def_Development_EtaleCohomology_TateTwists_TtTensExPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open scoped DirectSum TensorProduct
open LateralTheory LateralTheory.EtaleFoundations

theorem LateralTheory.EtaleFoundations.tt_tens_ex_of (hpre : tt_tens_pre) (hsh : tt_tens_sheafify) : tt_tens_ex := by sorry
