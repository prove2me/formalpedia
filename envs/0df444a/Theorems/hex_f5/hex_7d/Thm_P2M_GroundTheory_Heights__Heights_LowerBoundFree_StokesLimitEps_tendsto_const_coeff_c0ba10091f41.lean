-- Prove2me | Theorems.hex_f5.hex_7d.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_StokesLimitEps_tendsto_const_coeff_c0ba10091f41
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_StokesLimitEps_tendsto_const_coeff_c0ba10091f41
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T14:28:33.929643+00:00
-- url     : https://prove2.me/theorems/f57dbf4e-5efb-542f-b399-88b2e1eaa50b
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free Stokes Limit Eps tendsto const coeff c0ba10091f41: P2 M Ground Theory Heights  Heights Lower Bound Free Stokes Limit Eps tendsto const coeff c0ba10
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free Stokes Limit Eps tendsto const coeff c0ba10091f41 construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free Stokes Limit Eps tendsto const coeff c0ba10091f41 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PStokesLimitEps.lean#L54-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PStokesLimitEps.lean#L54-L63

import Mathlib
import Definitions.hex_e5.hex_78.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsStokesGeo
import Definitions.hex_70.hex_91.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsTopNPoly
import Definitions.hex_4b.hex_0b.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsOmNPoly
import Definitions.hex_29.hex_7c.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsMuMeasureLimit
import Definitions.hex_72.hex_7d.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PStokesLimitEps
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo Filter Topology
open GroundTheory.Heights₂.Heights.LowerBoundFree.StokesLimitEps
open Matrix

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_StokesLimitEps_tendsto_const_coeff_c0ba10091f41 {N : ℕ} (ℓ : ℕ → ℝ) (hN : 1 ≤ N) :
    Tendsto (fun m : ℕ => ∑ i ∈ Finset.range N, ℓ i * (1 / ((m + 1 : ℕ) : ℝ)) ^ i) atTop (𝓝 (ℓ 0)) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«StokesLimitEps».«tendsto_const_coeff» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_StokesLimitEps_tendsto_const_coeff_c0ba10091f41
