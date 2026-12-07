-- Prove2me | Theorems.hex_fa.hex_7d.Thm_GlobalTheory_CompanionTheory_BZPhiPG_Glue_extension_of_maps
-- name    : GlobalTheory.CompanionTheory.BZPhiPG.Glue.extension_of_maps
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T17:49:38.081025+00:00
-- url     : https://prove2.me/theorems/fa7d7e6d-f8e0-55c2-bc30-b0cb0eeb124e
-- title:
--   Glue: extension of maps
-- statement:
--   The Glue construction uses the extension of maps property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TwistedJacquetClosedOpenSequence.lean#L91-L143
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TwistedJacquetClosedOpenSequence.lean#L91-L143

import Mathlib
import Definitions.hex_e2.hex_5a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AvgVanish
import Definitions.hex_fa.hex_d7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ProjectionToTwistedEigenfunctionSupport
import Definitions.hex_89.hex_96.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsFiniteSupport
import Definitions.hex_39.hex_61.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SurjectiveIntertwinerQuotientEquiv
import Definitions.hex_f9.hex_46.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BijectiveIntertwinerSubrepEquiv
import Definitions.hex_aa.hex_a8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwistedJacquetClosedOpenSequence
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.BZMir GlobalTheory.BZMir.Leib GlobalTheory.RgGu.Leib GlobalTheory.CompanionTheory.BZPhiPG Topology
open scoped TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BZPhiPG GlobalTheory.CompanionTheory.BZPhiPG.Glue
open GlobalTheory.CompanionTheory.TwistedAverage GlobalTheory.CompanionTheory.PRep.JacExact

theorem GlobalTheory.CompanionTheory.BZPhiPG.Glue.extension_of_maps {M Y VC VO AC AO : Type} [Group M] [AddCommGroup Y] [Module ℂ Y] [AddCommGroup VC] [Module ℂ VC]
    [AddCommGroup VO] [Module ℂ VO] [AddCommGroup AC] [Module ℂ AC] [AddCommGroup AO] [Module ℂ AO]
    (ρ : Representation ℂ M Y) (πC : Representation ℂ M VC) (πO : Representation ℂ M VO)
    (aC : Representation ℂ M AC) (aO : Representation ℂ M AO)
    (jC : VC →ₗ[ℂ] AC) (jO : VO →ₗ[ℂ] AO) (hjC : Function.Injective jC) (hjO : Function.Injective jO)
    (hjCe : ∀ m v, jC (πC m v) = aC m (jC v)) (hjOe : ∀ m v, jO (πO m v) = aO m (jO v))
    (EC : Y →ₗ[ℂ] AC) (EO : Y →ₗ[ℂ] AO)
    (ECi : ∀ m y, EC (ρ m y) = aC m (EC y)) (EOi : ∀ m y, EO (ρ m y) = aO m (EO y))
    (hCmem : ∀ y, ∃ v, jC v = EC y) (hConto : ∀ v, ∃ y, EC y = jC v)
    (h1 : ∀ y, EC y = 0 → ∃ v, jO v = EO y) (h2 : ∀ y, EC y = 0 → EO y = 0 → y = 0)
    (h3 : ∀ v, ∃ y, EC y = 0 ∧ EO y = jO v) :
    ∃ S : Subrepresentation ρ, Nonempty ((subQuot S ⊥).Equiv πO) ∧ Nonempty ((subQuot ⊤ S).Equiv πC) := by sorry
