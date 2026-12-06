-- Prove2me | Theorems.hex_f9.hex_a5.Thm_GlobalTheory_CompanionTheory_PsiCondLoc_exists_int_kernel
-- name    : GlobalTheory.CompanionTheory.PsiCondLoc.exists_int_kernel
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-05T20:57:09.344476+00:00
-- url     : https://prove2.me/theorems/f9a531a8-03f3-5b11-a1aa-475aca2fcbfa
-- title:
--   Psi Cond Loc: exists int kernel
-- statement:
--   The Psi Cond Loc construction uses the exists int kernel property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CharacterConductorCondition.lean#L109-L147
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CharacterConductorCondition.lean#L109-L147

import Mathlib
import Definitions.hex_c6.hex_1c.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_UnramifiedWhittaker_BasisSet
import Definitions.hex_0e.hex_c2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CompactCovering_NCovAd
import Definitions.hex_09.hex_82.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ImportsExtraMore
import Definitions.hex_82.hex_9d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CharacterConductorCondition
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PsiCondLoc
open HeckeCharacterZeroLocus.SiegelWeilU NumberField IsDedekindDomain Filter Topology Metric
open Formalism.L2.SG.Pf.RescaleCore.NCov.AdCocptW
variable {F : Type} [Field F] [NumberField F]

theorem GlobalTheory.CompanionTheory.PsiCondLoc.exists_int_kernel {ψ : AddChar (AF F) ℂ} (hψ : IsCharAF F ψ) :
    ∃ α : 𝓞 F, α ≠ 0 ∧ ∀ y ∈ Formalism.UG.intAd F, ψ (pairA F 0 (algebraMap F (Af F) (α : F) * y)) = 1 := by sorry
