-- Prove2me | Theorems.hex_e6.hex_ac.Thm_GlobalTheory_LvT_PtModel_finite_inc_loc
-- name    : GlobalTheory.LvT.PtModel.finite_inc_loc
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T00:51:13.743157+00:00
-- url     : https://prove2.me/theorems/e6ac04a4-7e24-4577-924d-446ea0e23476
-- title:
--   Pt Model: finite inc loc
-- statement:
--   The Pt Model construction uses the finite inc loc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/FormsStableOfTgtEq.lean#L48-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/FormsStableOfTgtEq.lean#L48-L51

import Mathlib
import Definitions.hex_9e.hex_25.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_FormsStable
import Definitions.hex_83.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MemFormsIffExistsEquivariantExtensionStatement
import Definitions.hex_71.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LevelPrimeIncidenceFiniteFibresStableStatement
import Definitions.hex_92.hex_af.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_UopIsExtStatement
import Definitions.hex_17.hex_83.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LevelChainTransitionIsExtKernelSumStatement
import Definitions.hex_07.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_FormsStableOfTgtEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LvT
open Formalism.BasicNotions Classical NumberField
open Formalism.MainNotions.product_first_zeroth_parts (Ow tops wsum ten blk nfAll CSpan IntSpan Nm_succ wSh cTw)
variable {D : D7} {u : D.what₂.Word} {X : Ch D u} {i : ℕ}
open GlobalTheory.LvT.PtModel
variable (M : PtModel X i)

theorem GlobalTheory.LvT.PtModel.finite_inc_loc (v : X.A.vT) (p : M.Pt) : {q | (p.2 v).Inc q}.Finite := by sorry
