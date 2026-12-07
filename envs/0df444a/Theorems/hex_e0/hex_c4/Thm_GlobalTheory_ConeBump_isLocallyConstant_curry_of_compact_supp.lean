-- Prove2me | Theorems.hex_e0.hex_c4.Thm_GlobalTheory_ConeBump_isLocallyConstant_curry_of_compact_supp
-- name    : GlobalTheory.ConeBump.isLocallyConstant_curry_of_compact_supp
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T15:09:29.100135+00:00
-- url     : https://prove2.me/theorems/e0c4835b-56d3-5e19-aaaf-20854b034460
-- title:
--   Cone Bump: is Locally Constant curry of compact supp
-- statement:
--   The Cone Bump construction uses the is Locally Constant curry of compact supp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocallyConstantSchwartzIntegral.lean#L13-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocallyConstantSchwartzIntegral.lean#L13-L33

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_91.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCompactIsOpenUnitsAt
import Definitions.hex_4f.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConeFinIntEq
import Definitions.hex_b2.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocallyConstantSchwartzIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
open GlobalTheory GlobalTheory.ConeBump

theorem GlobalTheory.ConeBump.isLocallyConstant_curry_of_compact_supp {P Q Z : Type} [TopologicalSpace P]
    [TopologicalSpace Q] [Zero Z] (f : P → Q → Z) (C : Set Q) (hC : IsCompact C)
    (hlc : IsLocallyConstant (Function.uncurry f)) (hsupp : ∀ p q, q ∉ C → f p q = 0) :
    IsLocallyConstant f := by sorry
