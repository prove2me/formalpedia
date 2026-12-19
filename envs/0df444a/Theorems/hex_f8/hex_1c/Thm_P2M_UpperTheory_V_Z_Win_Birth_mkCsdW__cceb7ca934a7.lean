-- Prove2me | Theorems.hex_f8.hex_1c.Thm_P2M_UpperTheory_V_Z_Win_Birth_mkCsdW__cceb7ca934a7
-- name    : P2M_UpperTheory_V_Z_Win_Birth_mkCsdW__cceb7ca934a7
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-19T04:19:21.863597+00:00
-- url     : https://prove2.me/theorems/f81cf3b8-c015-5b6c-9e86-b4d157c3df4b
-- title:
--   P2 M Upper Theory V Z Win Birth mk Csd W  cceb7ca934a7: P2 M Upper Theory V Z Win Birth mk Csd W  cceb7ca934a7
-- statement:
--   The P2 M Upper Theory V Z Win Birth mk Csd W  cceb7ca934a7 construction uses the P2 M Upper Theory V Z Win Birth mk Csd W  cceb7ca934a7 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/AutomorphyLifting/PrimeIndexConstruction/RankFourAutomorphyOfTensor.lean#L16-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/AutomorphyLifting/PrimeIndexConstruction/RankFourAutomorphyOfTensor.lean#L16-L17

import Definitions.hex_51.hex_d7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_AutomorphyLifting_PrimeIndexConstruction_ThruBad
import Definitions.hex_74.hex_7a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_AutomorphyLifting_IsAutCsdA
import Definitions.hex_d0.hex_3c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_BaseChangeUnits_QuadraticInductionGL2Alt
import Definitions.hex_70.hex_5e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_CuspidalTwists_AutomorphyRankFourPolarizedAlt
import Definitions.hex_6c.hex_fe.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_AutomorphyLifting_PrimeIndexConstruction_RankFourAutomorphyOfTensor
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.N IsLocalRing Polynomial
open UpperTheory.V UpperTheory.V.Base UpperTheory.V.Alg UpperTheory.V.HV UpperTheory.V.GradeZeroInterpolatingElement GlobalTheory.CuspRep GlobalTheory.HeckeGal GlobalTheory.GalOfCusp UpperTheory.V.Af UpperTheory.V.Ws UpperTheory.V.Sd UpperTheory.V.Sd.S2 UpperTheory.V.Sd.S3 UpperTheory.V.Cu
open UpperTheory UpperTheory.V UpperTheory.V.Z UpperTheory.V.Z.Win UpperTheory.V.Z.Win.Birth

theorem P2M_UpperTheory_V_Z_Win_Birth_mkCsdW__cceb7ca934a7 {F Ω : Type} [Field F] [NumberField F] [Field Ω] [Algebra F Ω] {l : ℕ} [Fact l.Prime] {n : ℕ} [IsCMField F]
    {ι : Qbar l ≃+* ℂ} {r : G F Ω →* GL (Fin n) (Qbar l)} (h : UpperTheory.GalN.V.AutCsd0 ι r) (u : Continuous r → WitA ι r) : IsAutCsdA ι r := by sorry

alias «UpperTheory».«V».«Z».«Win».«Birth».«mkCsdW'» := P2M_UpperTheory_V_Z_Win_Birth_mkCsdW__cceb7ca934a7
