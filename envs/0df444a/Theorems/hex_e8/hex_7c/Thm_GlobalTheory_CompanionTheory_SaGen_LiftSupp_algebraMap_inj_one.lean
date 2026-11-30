-- Prove2me | Theorems.hex_e8.hex_7c.Thm_GlobalTheory_CompanionTheory_SaGen_LiftSupp_algebraMap_inj_one
-- name    : GlobalTheory.CompanionTheory.SaGen.LiftSupp.algebraMap_inj_one
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T22:16:37.197433+00:00
-- url     : https://prove2.me/theorems/e87c63ae-eb33-5a19-8b38-23a8548f74d6
-- title:
--   Lift Supp: algebra Map inj one
-- statement:
--   The Lift Supp construction uses the algebra Map inj one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalLiftSpecialSupport.lean#L48-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalLiftSpecialSupport.lean#L48-L51

import Mathlib
import Definitions.hex_30.hex_fe.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_PlaneSupports_PlaneSupp
import Definitions.hex_2d.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousSingleV
import Definitions.hex_2e.hex_92.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalLiftSpecialSupport
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_7a.hex_87.Thm_Formalism_TwoAdicCyclotomicDecomposition_AdmissibleUnits_inj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes IsDedekindDomain NumberField GlobalTheory.Published Sa2 GlobalTheory.CompanionTheory.SaGen
open scoped TensorProduct Topology
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SaGen GlobalTheory.CompanionTheory.SaGen.LiftSupp
variable {F E K : Type} [Field F] [NumberField F] [Field E] [Algebra F E] [Field K] [Algebra F K]
  [TopologicalSpace K]

theorem GlobalTheory.CompanionTheory.SaGen.LiftSupp.algebraMap_inj_one (P : PlaceMap F K) :
    algebraMap (AF F) (AF F ⊗[F] E) (P.inj 1) = iB P (1 : K ⊗[F] E) := by sorry
