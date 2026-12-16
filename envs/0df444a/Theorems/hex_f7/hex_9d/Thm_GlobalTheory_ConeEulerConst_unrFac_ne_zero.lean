-- Prove2me | Theorems.hex_f7.hex_9d.Thm_GlobalTheory_ConeEulerConst_unrFac_ne_zero
-- name    : GlobalTheory.ConeEulerConst.unrFac_ne_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T15:58:11.220503+00:00
-- url     : https://prove2.me/theorems/f79d5f87-7cd9-5e14-95c5-38581d219757
-- title:
--   Cone Euler Const: unr Fac ne zero
-- statement:
--   The Cone Euler Const construction uses the unr Fac ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TriplePairPeriodIdentityCaseB.lean#L25-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TriplePairPeriodIdentityCaseB.lean#L25-L37

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_91.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCompactIsOpenUnitsAt
import Definitions.hex_ff.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConeIntZero
import Definitions.hex_ec.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdemSmulUnitary
import Definitions.hex_41.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocCharEqValZpow
import Definitions.hex_c9.hex_b8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsPairOfIsTriple
import Definitions.hex_80.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnramifiedVacuumFixedByStabilizerStatement
import Definitions.hex_3a.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBStabilizerGlobalEvalStatement
import Definitions.hex_4c.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StabilizerPairModelGoodDescentStatement
import Definitions.hex_53.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianStabilizerNormalizedHaarFactorStatement
import Definitions.hex_b2.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeesawTripleImplicitIdentityStatement
import Definitions.hex_12.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeesawTripleImplicitUnfoldingStatement
import Definitions.hex_7c.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TriplePairPeriodIdentityCaseB
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix nonZeroDivisors
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ConeSoB GlobalTheory.ThK.ConeEuler GlobalTheory.UnrEuler
open scoped Classical
open GlobalTheory GlobalTheory.ConeEulerConst

theorem GlobalTheory.ConeEulerConst.unrFac_ne_zero {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    (ν : Chr F E) (𝔞 : FractionalIdeal (𝓞 E)⁰ E) {s : ℂ} (hs : 0 < s.re) (v : HeightOneSpectrum (𝓞 F)) :
    unrFac ν 𝔞 s v ≠ 0 := by sorry
