-- Prove2me | Theorems.hex_db.hex_b4.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_EmbeddingWeight_conjVec_smul_315b58f8e539
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_EmbeddingWeight_conjVec_smul_315b58f8e539
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T04:20:26.330433+00:00
-- url     : https://prove2.me/theorems/dbb4974a-b21c-4c20-a0b5-19e90b0f9535
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Embedding Weight conj Vec smul 315b58f8e539: P2 M Ground Theory Heights  Heights Hilbert Samuel Embedding Weight conj Vec smul 315b58f8e539
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Embedding Weight conj Vec smul 315b58f8e539 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Embedding Weight conj Vec smul 315b58f8e539 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PEmbeddingWeight.lean#L43-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PEmbeddingWeight.lean#L43-L46

import Mathlib
import Definitions.hex_c2.hex_b4.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsEmbeddingWeight
import Definitions.hex_e2.hex_06.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PCoordConeArithVar
import Definitions.hex_e3.hex_e1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterBridgeB
import Definitions.hex_21.hex_4d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PEmbeddingWeight
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo Filter Topology Set ComplexConjugate Manifold
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.EmbeddingWeight
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_EmbeddingWeight_conjVec_smul_315b58f8e539 (c : K → ℂ) (z : (Σ k, ι k) → ℂ) :
    conjVec (fun p => c p.1 * z p) = fun p => conj (c p.1) * conjVec z p := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«EmbeddingWeight».«conjVec_smul» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_EmbeddingWeight_conjVec_smul_315b58f8e539
