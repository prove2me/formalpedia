-- Prove2me | Theorems.hex_ee.hex_52.Thm_GlobalTheory_CompanionTheory_SW_BaseSimil_tuple_action_scalar_eq_mul
-- name    : GlobalTheory.CompanionTheory.SW.BaseSimil.tuple_action_scalar_eq_mul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T21:08:15.07661+00:00
-- url     : https://prove2.me/theorems/ee522eab-fc96-5fac-80bb-9c3cc9e45355
-- title:
--   Base Simil: tuple action scalar eq mul
-- statement:
--   The Base Simil construction uses the tuple action scalar eq mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SimilitudeOfScalarFormula.lean#L29-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SimilitudeOfScalarFormula.lean#L29-L36

import Mathlib
import Definitions.hex_0b.hex_13.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_BaseOneSide_PsiSide
import Definitions.hex_c4.hex_e3.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_SiegelWeilMeasureOfCongruentForm
import Definitions.hex_e0.hex_7c.Def_Development_WeilBound_CoreStatements_ThetaDilations_EulerMove
import Definitions.hex_35.hex_11.Def_Development_WeilBound_CoreStatements_ThetaDilations_SdTransport
import Definitions.hex_e1.hex_ed.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SimilitudeInvariance
import Definitions.hex_4f.hex_85.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThetaMeasureIndependentChoices
import Definitions.hex_2b.hex_01.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThetaMeasureSimilitude
import Definitions.hex_cb.hex_c0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SimilitudeOfScalarFormula
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology
open scoped TensorProduct ENNReal NNReal Matrix
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SW GlobalTheory.CompanionTheory.SW.BaseSimil
open PositivityTheory.Rg.Base1 PositivityTheory.SiegelWeilFormula.Densx
variable {F E : Type} [Field F] [Field E] [Algebra F E]

theorem GlobalTheory.CompanionTheory.SW.BaseSimil.tuple_action_scalar_eq_mul (R : Type) [CommRing R] [Algebra F R] (x : E) (hx : x ≠ 0) :
    actTup R (bc (inclR R) (g1 x hx)) =
      fun (X : Fin 1 → Fin 1 → R ⊗[F] E) a i => inclR R x * X a i := by sorry
