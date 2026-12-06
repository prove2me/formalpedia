-- Prove2me | Theorems.hex_fa.hex_8b.Thm_GlobalTheory_CompanionTheory_Gunr_sigR_inclR
-- name    : GlobalTheory.CompanionTheory.Gunr.sigR_inclR
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-05T21:23:16.809622+00:00
-- url     : https://prove2.me/theorems/fa8b555c-c8c4-5937-b89a-9597f5b154b3
-- title:
--   Gunr: sig R incl R
-- statement:
--   The Gunr construction uses the sig R incl R property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalMatrixIntegral.lean#L20-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalMatrixIntegral.lean#L20-L25

import Definitions.hex_c6.hex_1c.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_UnramifiedWhittaker_BasisSet
import Definitions.hex_6b.hex_a9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalMatrixIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Gunr
open HeckeCharacterZeroLocus.SiegelWeilU NumberField IsDedekindDomain PositivityTheory.PfSWUS.Loc PositivityTheory.SiegelWeilFormula.Gunr
open scoped TensorProduct

theorem GlobalTheory.CompanionTheory.Gunr.sigR_inclR {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E] (σ : E →ₐ[F] E)
    (v : HeightOneSpectrum (𝓞 F)) (e : E) :
    sigR (Fv F v) σ (inclR (F := F) (Fv F v) e) = inclR (F := F) (Fv F v) (σ e) := by sorry
