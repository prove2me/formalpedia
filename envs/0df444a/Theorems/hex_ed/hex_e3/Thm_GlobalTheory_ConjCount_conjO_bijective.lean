-- Prove2me | Theorems.hex_ed.hex_e3.Thm_GlobalTheory_ConjCount_conjO_bijective
-- name    : GlobalTheory.ConjCount.conjO_bijective
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T01:29:47.727008+00:00
-- url     : https://prove2.me/theorems/ede3e76f-0d0f-594d-9d7e-8043ace52ad6
-- title:
--   Conj Count: conj O bijective
-- statement:
--   The Conj Count construction uses the conj O bijective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EllipticMapUniformizationLine.lean#L66-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EllipticMapUniformizationLine.lean#L66-L68

import Mathlib
import Definitions.hex_41.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocCharEqValZpow
import Definitions.hex_40.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EllipticMapUniformizationLine
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.UnrEuler Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open scoped nonZeroDivisors
open Formalism.L2.Host (aboveF)
open GlobalTheory GlobalTheory.ConjCount
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.ConjCount.conjO_bijective (σ : E →ₐ[F] E) : Function.Bijective (conjO σ) := by sorry
