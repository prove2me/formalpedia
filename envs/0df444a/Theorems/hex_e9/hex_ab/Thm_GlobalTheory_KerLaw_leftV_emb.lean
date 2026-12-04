-- Prove2me | Theorems.hex_e9.hex_ab.Thm_GlobalTheory_KerLaw_leftV_emb
-- name    : GlobalTheory.KerLaw.leftV_emb
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T23:51:14.934015+00:00
-- url     : https://prove2.me/theorems/e9abc6b4-fc54-58ff-a9a0-8813d6ab5a12
-- title:
--   Ker Law: left V emb
-- statement:
--   The Ker Law construction uses the left V emb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ThCLeftStab.lean#L131-L135
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ThCLeftStab.lean#L131-L135

import Mathlib
import Definitions.hex_95.hex_62.Def_Development_AutomorphicArithmetic_CyclotomicBounds_RamifiedDiscriminants_OffSmall
import Definitions.hex_e5.hex_91.Def_Formalism_LocalToGlobal_KernelLattices_ThDistC
import Definitions.hex_59.hex_de.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SumRepsEquiv
import Definitions.hex_f3.hex_26.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SpanRangeEmb4EqTop
import Definitions.hex_ca.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NormalisedFamilySatisfiesEquivarianceLaws
import Definitions.hex_96.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SmulLatMatOf
import Definitions.hex_dd.hex_65.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsWeilOThZeroTriv
import Definitions.hex_93.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaTranslationIntertwinerUnitary
import Definitions.hex_bf.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_DeltaNeZero
import Definitions.hex_d1.hex_88.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_FieldIsoSelfDualAndPeriodLatticesAgree
import Definitions.hex_3d.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_HeisenbergCocycleFormIntegralSelfDual
import Definitions.hex_c5.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_AddSubgroupRepsExistenceCardSum
import Definitions.hex_10.hex_12.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LocPAAAndPrimesNe
import Definitions.hex_32.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IsSdLatTwOExpS
import Definitions.hex_00.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ThCLeftStab
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker Formalism.L2.Th1.H NumberField IsDedekindDomain Classical
open GlobalTheory.MomT GlobalTheory.MomT.CocInt GlobalTheory.ThetaMove
noncomputable section
open GlobalTheory GlobalTheory.KerLaw
variable {X : Fields} (A : Amb X) {a b : ℕ}

theorem GlobalTheory.KerLaw.leftV_emb (f : Sp X.E b →ₗ[X.E] Sp X.E b) (x : HomE X.E a b) : leftV A f (emb A x) = emb A (f ∘ₗ x) := by sorry
