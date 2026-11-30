-- Prove2me | Theorems.hex_db.hex_b3.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_bwE_single_mul_apply
-- name    : Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.bwE_single_mul_apply
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T17:22:31.928907+00:00
-- url     : https://prove2.me/theorems/dbb344e1-6c9e-5072-ac26-2a2c3cd5d1fc
-- title:
--   Local Lattice Bases: bw E single mul apply
-- statement:
--   The Local Lattice Bases construction uses the bw E single mul apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/PBwLocElim.lean#L71-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/PBwLocElim.lean#L71-L76

import Definitions.hex_71.hex_bd.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_LatticeInclusionOfDecompGlob
import Definitions.hex_34.hex_84.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PBwLocElim
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
open Formalism.BasicNotions NumberField
variable (O : Subring ℂ)
variable {O} {r : ℕ}

theorem Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.bwE_single_mul_apply (p q : Fin r) (x : ℂ) (M : Matrix (Fin r) (Fin r) ℂ) (a b : Fin r) :
    (Matrix.single p q x * M) a b = if a = p then x * M q b else 0 := by sorry
