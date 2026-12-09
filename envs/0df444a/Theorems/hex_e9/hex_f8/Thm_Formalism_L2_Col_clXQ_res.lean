-- Prove2me | Theorems.hex_e9.hex_f8.Thm_Formalism_L2_Col_clXQ_res
-- name    : Formalism.L2.Col.clXQ_res
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-09T17:58:19.065186+00:00
-- url     : https://prove2.me/theorems/e9f8e43b-4b48-59ab-867b-d9d87c91197e
-- title:
--   Col: cl XQ res
-- statement:
--   The Col construction uses the cl XQ res property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ChainLawXiQ.lean#L120-L136
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ChainLawXiQ.lean#L120-L136

import Definitions.hex_f8.hex_86.Def_Formalism_LocalToGlobal_Columns_ChainLawXi
import Definitions.hex_48.hex_11.Def_Formalism_LocalToGlobal_Columns_ChainTw
import Definitions.hex_e2.hex_c1.Def_Formalism_LocalToGlobal_Columns_ChainTwZero
import Definitions.hex_1a.hex_8e.Def_Formalism_LocalToGlobal_KernelLattices_KerHypAll
import Definitions.hex_41.hex_d3.Def_Formalism_LocalToGlobal_Columns_ChainLawXiQ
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
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Ker
variable {k : Type} [Field k] {n c : ℕ}

theorem Formalism.L2.Col.clXQ_res {r : (Fin (n + c) → k) ≃ₗ[k] (Fin (n + c) → k)} (hr : r ∈ Loc.R1 k n c) :
    ∃ g : (Fin n → k) ≃ₗ[k] (Fin n → k), ∀ x, r (Loc.inX k n c x) = Loc.inX k n c (g x) := by sorry
