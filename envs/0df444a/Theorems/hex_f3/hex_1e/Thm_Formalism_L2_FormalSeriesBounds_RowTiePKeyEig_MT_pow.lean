-- Prove2me | Theorems.hex_f3.hex_1e.Thm_Formalism_L2_FormalSeriesBounds_RowTiePKeyEig_MT_pow
-- name    : Formalism.L2.FormalSeriesBounds.RowTiePKeyEig.MT.pow
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T05:35:52.125103+00:00
-- url     : https://prove2.me/theorems/f31e77c2-5d22-512f-a742-311a827a9220
-- title:
--   MT: pow
-- statement:
--   The MT construction uses the pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTiePKeyEigA.lean#L48-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTiePKeyEigA.lean#L48-L51

import Definitions.hex_aa.hex_98.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePKeyDef
import Definitions.hex_34.hex_e7.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePGmExLem
import Definitions.hex_55.hex_a2.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePKeyEigA
import Theorems.hex_aa.hex_42.Thm_Formalism_BaseCaseIdentities_OrdGE_pow
import Theorems.hex_13.hex_cd.Thm_Formalism_L2_FormalSeriesBounds_RowTiePE0_Ord_pow
import Theorems.hex_a2.hex_dd.Thm_Formalism_L2_FormalSeriesBounds_RowTiePE0_TendsS_pow
import Theorems.hex_c4.hex_fa.Thm_Formalism_L2_FormalSeriesBounds_RowTiePLSmall_Close_pow
import Theorems.hex_66.hex_df.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_pow
import Theorems.hex_e6.hex_f8.Thm_ReciprocityTheory_PGsh_Up_MulStable_pow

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
variable {C : Type} [Field C] {V : VF C} {n : ℕ}
variable {A A' : ℕ → Matrix (Fin n) (Fin n) C} {B B' : Matrix (Fin n) (Fin n) C}

theorem Formalism.L2.FormalSeriesBounds.RowTiePKeyEig.MT.pow (h : MT V A B) (m : ℕ) : MT V (fun k => A k ^ m) (B ^ m) := by sorry
