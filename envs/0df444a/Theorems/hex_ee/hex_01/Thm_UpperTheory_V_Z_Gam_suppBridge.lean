-- Prove2me | Theorems.hex_ee.hex_01.Thm_UpperTheory_V_Z_Gam_suppBridge
-- name    : UpperTheory.V.Z.Gam.suppBridge
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-19T05:55:40.748068+00:00
-- url     : https://prove2.me/theorems/ee018e4c-b9eb-5e1a-a156-d386ff4ed313
-- title:
--   Gam: supp Bridge
-- statement:
--   The Gam construction uses the supp Bridge property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/GammaLaurentFactors/LocalEmbeddingNorms/SuppBridge.lean#L231-L271
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/GammaLaurentFactors/LocalEmbeddingNorms/SuppBridge.lean#L231-L271

import Definitions.hex_e6.hex_3a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_GammaLaurentFactors_HodgeTateFromSandwich
import Definitions.hex_ac.hex_61.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_HasSupportOfIsSubquotientProdIrr
import Definitions.hex_8f.hex_c7.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_BernsteinZelevinskyFiniteness
import Definitions.hex_8e.hex_4c.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_GeometricLemma
import Definitions.hex_7d.hex_ee.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JacquetModuleLeviTransport
import Definitions.hex_5c.hex_46.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JacquetMultiplicityPos
import Definitions.hex_c8.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsEquivDetCharacterOfIrreducibleRankLeOne
import Definitions.hex_99.hex_ea.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_FixedNeBotOfIsSubquotientOfIsCompact
import Definitions.hex_74.hex_d8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_GammaLaurentFactors_LocalEmbeddingNorms_SuppBridge
import Theorems.hex_42.hex_c8.Thm_Formalism_L2_SG_Pf_Sinf_levi
import Theorems.hex_d8.hex_5a.Thm_GlobalTheory_LiftsToSymplectic_levi
import Theorems.hex_4d.hex_01.Thm_GlobalTheory_Parabolic_mem_levi

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL ValuativeRel
open GroundTheory.Automorphic.GLnLocal (integralGL mem_integralGL_iff)
open GroundTheory.Automorphic.Parabolic (levi parabolicInd mem_levi leviUnipotent)
open scoped Classical
attribute [-instance] Formalism.DoubleCosetMeasures.instMeasGL
open UpperTheory.V.Z.Gam GroundTheory.Automorphic.GodementJacquet GroundTheory.Automorphic.Parabolic

theorem UpperTheory.V.Z.Gam.suppBridge :
    UpperTheory.V.Z.Gam.SuppBridge := by sorry
