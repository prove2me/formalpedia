-- Prove2me | Theorems.hex_dc.hex_28.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_MonomialShift_proof_b69ac5c283db
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_MonomialShift_proof_b69ac5c283db
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T08:53:37.71332+00:00
-- url     : https://prove2.me/theorems/dc288c3e-2875-46c4-a29f-27f9c5775d22
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Monomial Shift proof b69ac5c283db: P2 M Ground Theory Heights  Heights Hilbert Samuel Monomial Shift proof b69ac5c283db
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Monomial Shift proof b69ac5c283db construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Monomial Shift proof b69ac5c283db property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PMonomialShift.lean#L70-L155
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PMonomialShift.lean#L70-L155

import Mathlib
import Definitions.hex_d7.hex_0c.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsMonomialShift
import Definitions.hex_8e.hex_d6.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StatementsAntisym
import Definitions.hex_91.hex_b8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_IsMultiHomogXpow
import Definitions.hex_ad.hex_0d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PMonomialShift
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry Filter
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.MonomialShift
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_MonomialShift_proof_b69ac5c283db (hPack : PackingStatement) : MonomialShift.Statement := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«MonomialShift».«proof» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_MonomialShift_proof_b69ac5c283db
