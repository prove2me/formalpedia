-- Prove2me | Theorems.hex_ef.hex_e6.Thm_GlobalTheory_Shin_FlagDesc_inPar_nrm
-- name    : GlobalTheory.Shin.FlagDesc.inPar_nrm
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T01:57:20.056147+00:00
-- url     : https://prove2.me/theorems/efe6f59d-9ac2-590f-aa67-64504c6f7485
-- title:
--   Flag Desc: in Par nrm
-- statement:
--   The Flag Desc construction uses the in Par nrm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BlockUpperTwistedConjIffDefinedOverBase.lean#L95-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BlockUpperTwistedConjIffDefinedOverBase.lean#L95-L102

import Mathlib
import Definitions.hex_70.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OrthSubrepresentation
import Definitions.hex_d0.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaloisTwistedNormGLBasicPropertiesStatement
import Definitions.hex_27.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCoboundaryOfNormOneInSubalgebraStatement
import Definitions.hex_37.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockUpperTwistedConjIffDefinedOverBase
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial GlobalTheory.CuspGL GlobalTheory.BI GlobalTheory.Shin SemidirectProduct
open scoped Classical
open GlobalTheory GlobalTheory.Shin GlobalTheory.Shin.FlagDesc
variable {F F' : Type} [Field F] [Field F'] [Algebra F F']

theorem GlobalTheory.Shin.FlagDesc.inPar_nrm {a n : ℕ} (s : F' ≃ₐ[F] F') {x : GL (Fin n) F'} (h : InPar a x) : InPar a (nrm s x) := by sorry
