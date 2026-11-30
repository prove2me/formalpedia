-- Prove2me | Theorems.hex_e8.hex_d0.Thm_Formalism_L2_FormalSeriesBounds_RowTiePKeyEig_star_mem
-- name    : Formalism.L2.FormalSeriesBounds.RowTiePKeyEig.star_mem
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T05:47:03.990634+00:00
-- url     : https://prove2.me/theorems/e8d0fa5e-1579-551b-8a3d-f55f6b9ed5ed
-- title:
--   Row Tie PKey Eig: star mem
-- statement:
--   The Row Tie PKey Eig construction uses the star mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTiePKeyEigB.lean#L59-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTiePKeyEigB.lean#L59-L61

import Definitions.hex_55.hex_a2.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePKeyEigA
import Definitions.hex_83.hex_10.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePKeyJointDef
import Definitions.hex_81.hex_34.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePKeyTeichDef
import Definitions.hex_5f.hex_20.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePKeyEigB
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
open RowTiePE0 RowTiePKey RowTiePProj GmExArith
variable {C : Type} [Field C] {V : VF C} {O : Type} [CommRing O] {n d : ℕ} (K : KeyData C V O n d)

theorem Formalism.L2.FormalSeriesBounds.RowTiePKeyEig.star_mem {B : Matrix (Fin n) (Fin n) C} (hB : B ∈ Acl K) : (V.l : C)⁻¹ • (B ^ V.l ^ d - B) ∈ Acl K := by sorry
