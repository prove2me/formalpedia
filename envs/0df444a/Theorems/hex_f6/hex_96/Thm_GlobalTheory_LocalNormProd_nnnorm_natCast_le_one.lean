-- Prove2me | Theorems.hex_f6.hex_96.Thm_GlobalTheory_LocalNormProd_nnnorm_natCast_le_one
-- name    : GlobalTheory.LocalNormProd.nnnorm_natCast_le_one
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T19:11:20.461323+00:00
-- url     : https://prove2.me/theorems/f696b81c-4973-5736-9522-41bea7153cd2
-- title:
--   Local Norm Prod: nnnorm nat Cast le one
-- statement:
--   The Local Norm Prod construction uses the nnnorm nat Cast le one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteAdeleNormProductInteger.lean#L29-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteAdeleNormProductInteger.lean#L29-L31

import Mathlib
import Definitions.hex_fc.hex_ed.Def_Development_AbelianVarietyTheory_Definitions_Foundations_T2SpaceAdeleRing
import Definitions.hex_5d.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteAdeleNormProductInteger
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal ENNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.Doubling
open GlobalTheory GlobalTheory.LocalNormProd
variable {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))

theorem GlobalTheory.LocalNormProd.nnnorm_natCast_le_one (n : ℕ) : ‖(n : Fv F v)‖₊ ≤ 1 := by sorry
