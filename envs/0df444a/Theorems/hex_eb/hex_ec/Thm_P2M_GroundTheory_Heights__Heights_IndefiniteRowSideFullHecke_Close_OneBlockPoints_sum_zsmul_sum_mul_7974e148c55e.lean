-- Prove2me | Theorems.hex_eb.hex_ec.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_OneBlockPoints_sum_zsmul_sum_mul_7974e148c55e
-- name    : P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_OneBlockPoints_sum_zsmul_sum_mul_7974e148c55e
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T04:31:28.52413+00:00
-- url     : https://prove2.me/theorems/ebec4a28-0498-4a22-bcff-672578b86817
-- title:
--   P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Close One Block Points sum zsmul sum mul 7974e148c55e: P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Close One B
-- statement:
--   The P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Close One Block Points sum zsmul sum mul 7974e148c55e construction uses the P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Close One Block Points sum zsmul sum mul 7974e148c55e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/WeightedHomogeneous/ExistsNatMulIsIntegralFin.lean#L261-L269
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/WeightedHomogeneous/ExistsNatMulIsIntegralFin.lean#L261-L269

import Mathlib
import Definitions.hex_a4.hex_e9.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_Statements
import Definitions.hex_b5.hex_cf.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_SectionInjectivityHypothesesProjectiveLine
import Definitions.hex_92.hex_ed.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_PointHeightDegreeHypotheses
import Definitions.hex_8b.hex_a2.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_ExistsNatMulIsIntegralFin
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Close
open MvPolynomial NumberField Matrix
open ReciprocityTheory.ChartRestriction.G.Geo (mConeMap mCoordIdeal mcPts)
noncomputable section
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Close.OneBlockPoints
variable {K : Type} [Field K] [NumberField K]
omit [NumberField K]

theorem P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_OneBlockPoints_sum_zsmul_sum_mul_7974e148c55e {ι : Type*} [Fintype ι] {m : ℕ} (c : ι → ℤ) (u : ι → Fin m → K)
    (τ : K →+* ℂ) (w : Fin m → ℂ) :
    ∑ i, c i • ∑ j, τ (u i j) * w j = ∑ j, τ ((∑ i, c i • u i) j) * w j := by sorry

alias «GroundTheory».«Heights₂».«Heights».«IndefiniteRowSideFullHecke».«Close».«OneBlockPoints».«sum_zsmul_sum_mul» := P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_OneBlockPoints_sum_zsmul_sum_mul_7974e148c55e
