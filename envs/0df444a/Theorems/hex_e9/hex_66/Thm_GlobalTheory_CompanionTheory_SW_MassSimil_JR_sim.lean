-- Prove2me | Theorems.hex_e9.hex_66.Thm_GlobalTheory_CompanionTheory_SW_MassSimil_JR_sim
-- name    : GlobalTheory.CompanionTheory.SW.MassSimil.JR_sim
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T01:05:23.335092+00:00
-- url     : https://prove2.me/theorems/e966a231-1e6b-5eff-9767-51dd4df10828
-- title:
--   Mass Simil: JR sim
-- statement:
--   The Mass Simil construction uses the JR sim property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SimilitudeInvariance.lean#L16-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SimilitudeInvariance.lean#L16-L28

import Mathlib
import Definitions.hex_d7.hex_72.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ScalHHermScal
import Definitions.hex_09.hex_96.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SimilitudeBetweenNonemptySpheresStatement
import Definitions.hex_72.hex_5e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThetaMeasureIndependentChoicesStatement
import Definitions.hex_12.hex_13.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThetaMeasureSimilitudeStatement
import Definitions.hex_a5.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GramFibreMeasureLocalStatement
import Definitions.hex_2e.hex_3d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SimilitudeScalingHermitianMeasureStatement
import Definitions.hex_e1.hex_ed.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SimilitudeInvariance
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SW GlobalTheory.CompanionTheory.SW.MassSimil

theorem GlobalTheory.CompanionTheory.SW.MassSimil.JR_sim {F E : Type} [Field F] [Field E] [Algebra F E] (R : Type) [CommRing R] [Algebra F R] (σ : E →ₐ[F] E) {M : ℕ}
    (J : Matrix (Fin M) (Fin M) E) (γ : GL (Fin M) E) (l : F)
    (hγ : cT (σ : E →+* E) (γ : Matrix (Fin M) (Fin M) E) * J * (γ : Matrix (Fin M) (Fin M) E) = (algebraMap F E l) • J) :
    cT (sigR R σ) ((bc (inclR R) γ : GL (Fin M) (R ⊗[F] E)) : Matrix (Fin M) (Fin M) (R ⊗[F] E)) * JR R J *
        ((bc (inclR R) γ : GL (Fin M) (R ⊗[F] E)) : Matrix (Fin M) (Fin M) (R ⊗[F] E)) =
      (algebraMap R (R ⊗[F] E) (algebraMap F R l)) • JR R J := by sorry
