-- Prove2me | Theorems.hex_ff.hex_9d.Thm_Formalism_L2_Col_clPf_cons_k
-- name    : Formalism.L2.Col.clPf_cons_k
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T00:26:43.54434+00:00
-- url     : https://prove2.me/theorems/ff9db5a6-605a-5834-9d68-071dd5ce693a
-- title:
--   Col: cl Pf cons k
-- statement:
--   The Col construction uses the cl Pf cons k property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ChainLawPhiA.lean#L229-L235
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ChainLawPhiA.lean#L229-L235

import Definitions.hex_dc.hex_b5.Def_Formalism_LocalToGlobal_Columns_ChainLawPhi
import Definitions.hex_3b.hex_d1.Def_Formalism_LocalToGlobal_Columns_StdBasisFlagSubmoduleOfBlockTriangular
import Definitions.hex_59.hex_c5.Def_Formalism_LocalToGlobal_Columns_ChainLawPhiA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
variable {k : Type} [CommRing k] {k₀ rS r t : ℕ}

theorem Formalism.L2.Col.clPf_cons_k {i : ℕ} : symIdx k₀ rS (k₀ + i + 1) = symIdx k₀ rS (k₀ + i) + 1 ∨ k₀ + i + 1 = k₀ + rS := by sorry
