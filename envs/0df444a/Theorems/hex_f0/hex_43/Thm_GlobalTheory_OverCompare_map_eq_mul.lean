-- Prove2me | Theorems.hex_f0.hex_43.Thm_GlobalTheory_OverCompare_map_eq_mul
-- name    : GlobalTheory.OverCompare.map_eq_mul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T01:07:54.152823+00:00
-- url     : https://prove2.me/theorems/f043ca2a-50c9-54a6-b6bb-473be4deda3c
-- title:
--   Over Compare: map eq mul
-- statement:
--   The Over Compare construction uses the map eq mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ValuedAlgebraMapLtOneIff.lean#L155-L183
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ValuedAlgebraMapLtOneIff.lean#L155-L183

import Mathlib
import Definitions.hex_6b.hex_ab.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_SplittingProjection
import Definitions.hex_04.hex_72.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_OverPlaceIntegralForm
import Definitions.hex_d2.hex_86.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsGlobalUniformizerResidueRepresentatives
import Definitions.hex_39.hex_3d.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_SplitUnitaryGroupIso
import Definitions.hex_ef.hex_96.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Transport
import Definitions.hex_8e.hex_04.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Stabstd
import Definitions.hex_93.hex_80.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ValuedAlgebraMapLtOneIff
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.OverCompare
open NumberField IsDedekindDomain Matrix Formalism.UG Formalism.BasicNotions
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {v : HeightOneSpectrum (𝓞 F)}

theorem GlobalTheory.OverCompare.map_eq_mul (hdeg : Module.finrank F E = 2) (P Q : HeightOneSpectrum (𝓞 E)) (hne : P ≠ Q)
    (hP : v.asIdeal.map (algebraMap (𝓞 F) (𝓞 E)) ≤ P.asIdeal)
    (hQ : v.asIdeal.map (algebraMap (𝓞 F) (𝓞 E)) ≤ Q.asIdeal) :
    v.asIdeal.map (algebraMap (𝓞 F) (𝓞 E)) = P.asIdeal * Q.asIdeal := by sorry
