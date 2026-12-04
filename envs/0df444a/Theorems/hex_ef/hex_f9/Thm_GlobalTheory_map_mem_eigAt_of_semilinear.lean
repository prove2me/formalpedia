-- Prove2me | Theorems.hex_ef.hex_f9.Thm_GlobalTheory_map_mem_eigAt_of_semilinear
-- name    : GlobalTheory.map_mem_eigAt_of_semilinear
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T09:43:28.004596+00:00
-- url     : https://prove2.me/theorems/eff9d0a5-c65e-5748-ad99-38597115a9e1
-- title:
--   Global Theory: map mem eig At of semilinear
-- statement:
--   The Global Theory construction uses the map mem eig At of semilinear property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsEigAtInfRangeNeBotOfMemSpan.lean#L9-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsEigAtInfRangeNeBotOfMemSpan.lean#L9-L29

import Mathlib
import Definitions.hex_3b.hex_71.Def_Formalism_LocalToGlobal_Columns_HeckeSp
import Definitions.hex_01.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ISupIndepEigAtOfAnyFamily
import Definitions.hex_5e.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEigAtInfRangeNeBotOfMemSpan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.L2.Col
open GlobalTheory

theorem GlobalTheory.map_mem_eigAt_of_semilinear {K V W I : Type} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module ℂ W] (σ : K →+* ℂ) (j : V →ₛₗ[σ] W) (op : I → Module.End K V)
    (T : I → Module.End ℂ W) (hT : ∀ i v, T i (j v) = j (op i v)) (y : I → K) (v : V)
    (hv : v ∈ eigAt op y) : j v ∈ eigAt T (fun i => σ (y i)) := by sorry
