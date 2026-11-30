-- Prove2me | Theorems.hex_f6.hex_d3.Thm_GlobalTheory_Mem_Chr_CharModel_prod_local
-- name    : GlobalTheory.Mem.Chr.CharModel.prod_local
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T00:48:12.344872+00:00
-- url     : https://prove2.me/theorems/f6d37a62-e91c-5651-abe5-aabab6d5ecdc
-- title:
--   Char Model: prod local
-- statement:
--   The Char Model construction uses the prod local property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/AbsCharNotUnitary.lean#L281-L302
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/AbsCharNotUnitary.lean#L281-L302

import Mathlib
import Definitions.hex_14.hex_f0.Def_Formalism_LocalToGlobal_UnitaryNorms_MemFIffReal
import Definitions.hex_87.hex_6a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ValuedAlgebraMapEqOne
import Definitions.hex_31.hex_8f.Def_Development_AbelianVarietyTheory_Definitions_Foundations_DiagUnitsEqLocalIdele
import Definitions.hex_6f.hex_1a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsUnitaryOfOrder
import Definitions.hex_31.hex_87.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsUniqueIdeleOfLinearEquivQuotientLocal
import Definitions.hex_41.hex_66.Def_Development_AbelianVarietyTheory_Definitions_Foundations_AbsCharNotUnitary
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain nonZeroDivisors
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Chr.CharModel
variable {F : Type} [Field F] [NumberField F]

theorem GlobalTheory.Mem.Chr.CharModel.prod_local (k : Fˣ) (T : Finset (HeightOneSpectrum (𝓞 F))) :
    ((infDiag k * ∏ v ∈ T, localIdele F v (atFin v k) : Ideles F) : AdeleRing (𝓞 F) F) =
      (((diagUnits F k : Ideles F) : AdeleRing (𝓞 F) F).1, cut ((diagUnits F k : Ideles F) : AdeleRing (𝓞 F) F).2 T) := by sorry
