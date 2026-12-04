-- Prove2me | Theorems.hex_e2.hex_0f.Thm_GlobalTheory_LocalGlobalChar_isPlaceIdem
-- name    : GlobalTheory.LocalGlobalChar.isPlaceIdem
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T09:12:57.790875+00:00
-- url     : https://prove2.me/theorems/e20f45d8-5822-58b3-bd25-ef20cf02d38e
-- title:
--   Local Global Char: is Place Idem
-- statement:
--   The Local Global Char construction uses the is Place Idem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryAdelicCharacterTrivialOfLocal.lean#L155-L157
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryAdelicCharacterTrivialOfLocal.lean#L155-L157

import Mathlib
import Definitions.hex_4b.hex_07.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnitaryOnTheta
import Definitions.hex_8c.hex_83.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SupportedSubgroupSplitCommutePrimeIdempotents
import Definitions.hex_e8.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryAdelicCharacterTrivialOfLocal
import Theorems.hex_da.hex_3f.Thm_Formalism_FrobeniusOrbits_Group_ind

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix GlobalTheory.WeilParts
open scoped TensorProduct Kronecker ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.LocalGlobalChar
open Filter Topology GlobalTheory.IdemSupport
variable {D : D7}

theorem GlobalTheory.LocalGlobalChar.isPlaceIdem (v : HeightOneSpectrum (𝓞 D.host.F)) : IsPlaceIdem D v (pairA D.host.F 0 (ind {v})) := by sorry
