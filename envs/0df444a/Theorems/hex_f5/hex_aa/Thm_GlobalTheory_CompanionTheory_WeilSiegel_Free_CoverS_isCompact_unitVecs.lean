-- Prove2me | Theorems.hex_f5.hex_aa.Thm_GlobalTheory_CompanionTheory_WeilSiegel_Free_CoverS_isCompact_unitVecs
-- name    : GlobalTheory.CompanionTheory.WeilSiegel.Free.CoverS.isCompact_unitVecs
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T07:40:07.171957+00:00
-- url     : https://prove2.me/theorems/f5aace18-377e-503b-ae30-ca0d98b8bec1
-- title:
--   Cover S: is Compact unit Vecs
-- statement:
--   The Cover S construction uses the is Compact unit Vecs property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SplitLocalCompactCoverByUnits.lean#L60-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SplitLocalCompactCoverByUnits.lean#L60-L72

import Mathlib
import Definitions.hex_26.hex_e2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HypOneZeroZero
import Definitions.hex_32.hex_e9.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NonemptyAlgHomOfNotIsField
import Definitions.hex_6d.hex_00.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DoublingNormDetSplitPlaceLatticeIntersection
import Definitions.hex_e7.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNormEqInv
import Definitions.hex_cb.hex_a6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SplitLocalCompactCoverByUnits
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WeilSiegel GlobalTheory.CompanionTheory.WeilSiegel.Free GlobalTheory.CompanionTheory.WeilSiegel.Free.CoverS
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU NumberField IsDedekindDomain
open scoped TensorProduct NNReal
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {v : HeightOneSpectrum (𝓞 F)} {M : ℕ}

theorem GlobalTheory.CompanionTheory.WeilSiegel.Free.CoverS.isCompact_unitVecs (h : IsCMExt F E σ) (τ : E →ₐ[F] Fv F v) : IsCompact (unitVecs (M := M) σ τ) := by sorry
