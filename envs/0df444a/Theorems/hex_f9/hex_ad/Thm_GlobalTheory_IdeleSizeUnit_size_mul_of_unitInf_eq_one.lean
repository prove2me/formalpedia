-- Prove2me | Theorems.hex_f9.hex_ad.Thm_GlobalTheory_IdeleSizeUnit_size_mul_of_unitInf_eq_one
-- name    : GlobalTheory.IdeleSizeUnit.size_mul_of_unitInf_eq_one
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T10:03:14.644172+00:00
-- url     : https://prove2.me/theorems/f9ad745d-ba20-5bc2-a289-67c1658f137c
-- title:
--   Idele Size Unit: size mul of unit Inf eq one
-- statement:
--   The Idele Size Unit construction uses the size mul of unit Inf eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IdeleDecaySizeArchimedeanUnitInvariant.lean#L28-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IdeleDecaySizeArchimedeanUnitInvariant.lean#L28-L47

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_d0.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DecayNonneg
import Definitions.hex_e5.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbsInfEqOne
import Definitions.hex_2f.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdeleDecaySizeArchimedeanUnitInvariant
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

theorem GlobalTheory.IdeleSizeUnit.size_mul_of_unitInf_eq_one : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (b h : (AE F E)ˣ),
    (∀ w, GlobalTheory.Doubling.unitInf F E w b = 1) → GlobalTheory.IdeleDecay.size F E (b * h : (AE F E)ˣ).1 = GlobalTheory.IdeleDecay.size F E h.1 := by sorry
