-- Prove2me | Theorems.hex_de.hex_c0.Thm_Formalism_MainNotions_J_thetaT_injective_of_onto
-- name    : Formalism.MainNotions.J.thetaT_injective_of_onto
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T04:16:18.111266+00:00
-- url     : https://prove2.me/theorems/dec0acb2-5a53-464a-bf6d-366b1d51d869
-- title:
--   J: theta T injective of onto
-- statement:
--   The J construction uses the theta T injective of onto property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/AdmissibleParameterJoins/NandDIVa.lean#L51-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/AdmissibleParameterJoins/NandDIVa.lean#L51-L60

import Definitions.hex_05.hex_0d.Def_P2M_Def_Formalism_LocalRingCardinality_DataParams__2f04736ecd6a9218
import Definitions.hex_aa.hex_52.Def_Formalism_LocalRingCardinality_DataDIV
import Definitions.hex_49.hex_e4.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_NandDIVa
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.J
open Formalism.BasicNotions

theorem Formalism.MainNotions.J.thetaT_injective_of_onto {R : Ranks} (D : Rows.Data R) (μ : D.Tup) (j : ℕ)
    (h : Function.Surjective (D.thetaP μ j)) : Function.Injective (D.thetaT μ j) := by sorry
