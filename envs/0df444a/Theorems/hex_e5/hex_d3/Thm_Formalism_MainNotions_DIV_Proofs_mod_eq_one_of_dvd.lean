-- Prove2me | Theorems.hex_e5.hex_d3.Thm_Formalism_MainNotions_DIV_Proofs_mod_eq_one_of_dvd
-- name    : Formalism.MainNotions.DIV.Proofs.mod_eq_one_of_dvd
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T19:23:27.6996+00:00
-- url     : https://prove2.me/theorems/e5d36437-2710-4898-b03c-daf5c5e64172
-- title:
--   Proofs: mod eq one of dvd
-- statement:
--   The Proofs construction uses the mod eq one of dvd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/SlopeExcess/ExcSplitOfGMod.lean#L11-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/SlopeExcess/ExcSplitOfGMod.lean#L11-L13

import Definitions.hex_fc.hex_37.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_GandSl
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_6f.hex_63.Def_Formalism_LocalRingCardinality_IntCastDvdOfDvdIntegers
import Definitions.hex_8c.hex_5c.Def_Formalism_SharpRestriction_Divisibility_SlopeExcess_ExcSplitOfGMod
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV Formalism.MainNotions.DIV.Proofs
open Formalism.BasicNotions

theorem Formalism.MainNotions.DIV.Proofs.mod_eq_one_of_dvd {N M a : ℕ} (h : N % M = 1) (ha : a ∣ M) (h1 : 1 < a) : N % a = 1 := by sorry
