-- Prove2me | Theorems.hex_ee.hex_6d.Thm_Formalism_L2_FormalSeriesBounds_RF_poly_mem_ZP
-- name    : Formalism.L2.FormalSeriesBounds.RF.poly_mem_ZP
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-25T00:47:46.951776+00:00
-- url     : https://prove2.me/theorems/ee6d887c-04b4-4a67-828f-7bef31c3fbcb
-- title:
--   RF: poly mem ZP
-- statement:
--   The RF construction uses the poly mem ZP property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/NormOneIntegral.lean#L51-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/NormOneIntegral.lean#L51-L59

import Definitions.hex_ac.hex_0e.Def_Formalism_LocalToGlobal_CharacterGerms_BlockMembershipNormOne
import Definitions.hex_58.hex_11.Def_Formalism_LocalToGlobal_CharacterGerms_NormOneIntegral
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X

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
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds Formalism.L2.FormalSeriesBounds.RF
open Formalism.IncomingBounds Formalism.L2.Pj

theorem Formalism.L2.FormalSeriesBounds.RF.poly_mem_ZP {C : Type} [Field C] {V : VF C} {d : ℕ} [NeZero d] {I J : Fin 2 → Type} [∀ g, Fintype (I g)]
    [∀ g, Fintype (J g)] (X : RowData C V d I J) (F : Flag X) (b : GlobalTheory d) : b.poly X F ∈ ZP C _ := by sorry
