-- Prove2me | Theorems.hex_f2.hex_a1.Thm_Formalism_L2_Col_clPf_mul_assoc
-- name    : Formalism.L2.Col.clPf_mul_assoc
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T01:28:53.755714+00:00
-- url     : https://prove2.me/theorems/f2a19084-6531-5448-baa9-11fa79fd94ac
-- title:
--   Col: cl Pf mul assoc
-- statement:
--   The Col construction uses the cl Pf mul assoc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ChainLawPhiPf.lean#L15-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ChainLawPhiPf.lean#L15-L22

import Definitions.hex_59.hex_c5.Def_Formalism_LocalToGlobal_Columns_ChainLawPhiA
import Definitions.hex_5d.hex_8d.Def_Formalism_LocalToGlobal_Columns_OcbTIntOfStab
import Definitions.hex_b1.hex_ff.Def_Formalism_LocalToGlobal_Columns_FirstUnfoldingEqZeroOfNotIntegral
import Definitions.hex_e2.hex_ce.Def_Formalism_LocalToGlobal_Columns_ChainLawPhiPf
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
variable {k : Type} [CommRing k]

theorem Formalism.L2.Col.clPf_mul_assoc (N A : ℕ) (G X C : ℕ → ℕ → k) :
    clPfMul A (clPfMul N G X) C = clPfMul N G (clPfMul A X C) := by sorry
