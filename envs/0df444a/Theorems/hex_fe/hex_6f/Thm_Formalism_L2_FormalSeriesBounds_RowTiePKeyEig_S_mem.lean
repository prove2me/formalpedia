-- Prove2me | Theorems.hex_fe.hex_6f.Thm_Formalism_L2_FormalSeriesBounds_RowTiePKeyEig_S_mem
-- name    : Formalism.L2.FormalSeriesBounds.RowTiePKeyEig.S_mem
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T05:43:41.624415+00:00
-- url     : https://prove2.me/theorems/fe6f203b-884f-4084-974a-8d118062a1ff
-- title:
--   Row Tie PKey Eig: S mem
-- statement:
--   The Row Tie PKey Eig construction uses the S mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTiePKeyEigA.lean#L156-L157
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTiePKeyEigA.lean#L156-L157

import Definitions.hex_aa.hex_98.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePKeyDef
import Definitions.hex_34.hex_e7.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePGmExLem
import Definitions.hex_55.hex_a2.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePKeyEigA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.L2.FormalSeriesBounds.RowTiePKeyEig
open RowTiePE0 RowTiePKey RowTiePProj
variable {C : Type} [Field C] {V : VF C} {O : Type} [CommRing O] {n d : ℕ} (K : KeyData C V O n d)

theorem Formalism.L2.FormalSeriesBounds.RowTiePKeyEig.S_mem (x : O) : K.P * K.ρ x ∈ Acl K := by sorry
