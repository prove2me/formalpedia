-- Prove2me | Theorems.hex_e2.hex_d0.Thm_P2M_Formalism_BasicNotions_Examples__NZ_torM_inv_b1d5144cefa8
-- name    : P2M_Formalism_BasicNotions_Examples__NZ_torM_inv_b1d5144cefa8
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T21:33:57.75089+00:00
-- url     : https://prove2.me/theorems/e2d0367e-1b3c-5a29-bdab-94e71d259cf9
-- title:
--   P2 M Formalism Basic Notions Examples  NZ tor M inv b1d5144cefa8: P2 M Formalism Basic Notions Examples  NZ tor M inv b1d5144cefa8
-- statement:
--   The P2 M Formalism Basic Notions Examples  NZ tor M inv b1d5144cefa8 construction uses the P2 M Formalism Basic Notions Examples  NZ tor M inv b1d5144cefa8 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZLevI.lean#L52-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZLevI.lean#L52-L58

import Definitions.hex_7c.hex_41.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZLevH
import Definitions.hex_3c.hex_93.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZLevI
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Examples₂ Formalism.BasicNotions.Examples₂.NZ
open Formalism.GradedWeylDivisibility Formalism.MainNotions.G Formalism.L2.G.Model Formalism.MainNotions.G.LatticeSystems
variable {p : ℕ} {O Kf : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field Kf] [Algebra O Kf]
  [CharZero Kf] (P : Places p O Kf) (hp : (p : Kf) ≠ 0)

theorem P2M_Formalism_BasicNotions_Examples__NZ_torM_inv_b1d5144cefa8 (v0 a0 v) : (((torM P v0 a0 v)⁻¹ : GL (Fin (P.m + 1)) (P.Qq v)) : Matrix _ _ _) =
    Matrix.diagonal fun a => (dT P v0 a0 v a)⁻¹ := by sorry

alias «Formalism».«BasicNotions».«Examples₂».«NZ».«torM_inv» := P2M_Formalism_BasicNotions_Examples__NZ_torM_inv_b1d5144cefa8
