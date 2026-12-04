-- Prove2me | Theorems.hex_fc.hex_06.Thm_Formalism_L2_GlobalTheoryTheory_Br_blkDg_lc
-- name    : Formalism.L2.GlobalTheoryTheory.Br.blkDg_lc
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T18:45:12.962488+00:00
-- url     : https://prove2.me/theorems/fc066689-8712-53dd-8217-e844823d9a3e
-- title:
--   Br: blk Dg lc
-- statement:
--   The Br construction uses the blk Dg lc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/BlockActions/FormsExtendHolds.lean#L25-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/BlockActions/FormsExtendHolds.lean#L25-L27

import Definitions.hex_70.hex_16.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_StabFunGen
import Definitions.hex_07.hex_2a.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_FormsExtendHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.Br
open Formalism.BasicNotions Formalism.L2.Forms NumberField IsDedekindDomain Matrix Formalism.UG
open scoped TensorProduct
variable {K : Type} {n : ℕ}

theorem Formalism.L2.GlobalTheoryTheory.Br.blkDg_lc [Zero K] [One K] (h : n + 1 = n + 1) (M : Matrix (Fin n) (Fin n) K) (j : Fin n) :
    blkDg h M (Fin.last n) j.castSucc = 0 := by sorry
