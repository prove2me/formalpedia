-- Prove2me | Theorems.hex_e6.hex_ce.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_hsSq_submatrix
-- name    : Formalism.L2.GlobalTheoryTheory.FamRec.hsSq_submatrix
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T17:19:33.720594+00:00
-- url     : https://prove2.me/theorems/e6ceb4b9-c71a-5b07-bdac-82834377f476
-- title:
--   Fam Rec: hs Sq submatrix
-- statement:
--   The Fam Rec construction uses the hs Sq submatrix property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/FamRecP.lean#L495-L501
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/FamRecP.lean#L495-L501

import Definitions.hex_19.hex_08.Def_Formalism_LocalToGlobal_GlobalTheory_FamRec
import Definitions.hex_63.hex_73.Def_Formalism_LocalToGlobal_GlobalTheory_FamRecP
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain Matrix
open Module NumberField IsDedekindDomain
open Module NumberField IsDedekindDomain Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.FamRec
open Formalism Formalism.BasicNotions Formalism.MainNotions Formalism.HN Formalism.LFunctionChainParameters

theorem Formalism.L2.GlobalTheoryTheory.FamRec.hsSq_submatrix {m n m' n' : Type} [Fintype m] [Fintype n] [Fintype m'] [Fintype n'] (M : Matrix m n ℂ)
    (e : m' ≃ m) (e' : n' ≃ n) : HilbertSchmidtNormSquare.hsSq (M.submatrix e e') = HilbertSchmidtNormSquare.hsSq M := by sorry
