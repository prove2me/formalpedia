-- Prove2me | Theorems.hex_fa.hex_6e.Thm_GlobalTheory_CompanionTheory_IwaHaar_mem_K_iff
-- name    : GlobalTheory.CompanionTheory.IwaHaar.mem_K_iff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T17:52:58.725925+00:00
-- url     : https://prove2.me/theorems/fa6e8cf2-068c-5c0e-8bf2-5d0e155725e8
-- title:
--   Iwa Haar: mem K iff
-- statement:
--   The Iwa Haar construction uses the mem K iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IwasawaHaarMeasureDecomposition.lean#L314-L327
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IwasawaHaarMeasureDecomposition.lean#L314-L327

import Mathlib
import Definitions.hex_8f.hex_d6.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocalWhittakerDuality_WhittakerFunctionalEquationAdditive
import Definitions.hex_60.hex_10.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Th
import Definitions.hex_30.hex_4a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IwasawaDecompositionGlTwoHolds
import Definitions.hex_ea.hex_96.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TestVectorNonvanishingLocal
import Definitions.hex_d4.hex_01.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IwasawaHaarMeasureDecomposition
import Theorems.hex_be.hex_20.Thm_GlobalTheory_CompanionTheory_LocalTestVectors_secondCountable_GL2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K.GL2LocalData GlobalTheory.CompanionTheory.DampedZetaMajorant
open scoped ValuativeRel
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.IwaHaar
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]
attribute [local instance] secondCountable_units GlobalTheory.CompanionTheory.LocalTestVectors.secondCountable_GL2
attribute [local instance] finite_restrict
attribute [local instance] haar_inst
attribute [local instance] right_inst
omit [MeasurableSpace F] [BorelSpace F]

theorem GlobalTheory.CompanionTheory.IwaHaar.mem_K_iff {p : Fˣ × Fˣ × GL (Fin 2) F} (hp : p.2.2 ∈ GLnLocal.integralGL F 2) (x : F) :
    uni2 x * hI p ∈ GLnLocal.integralGL F 2 ↔
      (modulus (p.1 : F) = 1 ∧ modulus (p.2.1 : F) = 1) ∧ x ∈ 𝒪[F] := by sorry
