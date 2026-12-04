-- Prove2me | Theorems.hex_ec.hex_fd.Thm_Formalism_L2_Col_topNum_of
-- name    : Formalism.L2.Col.topNum_of
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T00:32:42.758814+00:00
-- url     : https://prove2.me/theorems/ecfd4715-ad99-5e27-b9dc-4308fea996dc
-- title:
--   Col: top Num of
-- statement:
--   The Col construction uses the top Num of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/XtPhiTopGCongr.lean#L21-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/XtPhiTopGCongr.lean#L21-L34

import Definitions.hex_a0.hex_84.Def_Formalism_LocalToGlobal_Columns_XiTopTilRefHolds
import Definitions.hex_af.hex_58.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_MemGoodPrimesOfNoExceptional
import Definitions.hex_ae.hex_09.Def_Formalism_LocalToGlobal_Columns_XtPhiTopGCongr
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Ker
variable {X : Fields} {Pr : Primes X} {R : Ranks}

theorem Formalism.L2.Col.topNum_of {m2 : ℕ} (hm : R.m = m2 + 2) : TopNum R (m2 + 1) := by sorry
