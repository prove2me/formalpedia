-- Prove2me | Theorems.hex_f9.hex_d0.Thm_P2M_Formalism_BasicNotions_Examples__NZ_natAct_inv_lowT_108c9e2ede16
-- name    : P2M_Formalism_BasicNotions_Examples__NZ_natAct_inv_lowT_108c9e2ede16
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T03:55:40.845699+00:00
-- url     : https://prove2.me/theorems/f9d0a513-3b3e-58b4-ad76-d938b8547821
-- title:
--   P2 M Formalism Basic Notions Examples  NZ nat Act inv low T 108c9e2ede16: P2 M Formalism Basic Notions Examples  NZ nat Act inv low T 108c9e2ede16
-- statement:
--   The P2 M Formalism Basic Notions Examples  NZ nat Act inv low T 108c9e2ede16 construction uses the P2 M Formalism Basic Notions Examples  NZ nat Act inv low T 108c9e2ede16 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZLevG.lean#L83-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZLevG.lean#L83-L98

import Definitions.hex_d4.hex_8b.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZLevF
import Definitions.hex_90.hex_0d.Def_Formalism_SharpRestriction_GrowthBounds_TensorLatticeBounds_DataForm
import Definitions.hex_ba.hex_3d.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZLevG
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
  [CharZero Kf] (P : Places p O Kf)

theorem P2M_Formalism_BasicNotions_Examples__NZ_natAct_inv_lowT_108c9e2ede16 (b : Kf) (hb : b ≠ 0) (A : ∀ v, GL (Fin (P.m + 1)) (P.Qq v))
    (hA : ∀ v, LowT (A v : Matrix (Fin (P.m + 1)) (Fin (P.m + 1)) (P.Qq v)))
    (hd : ∀ v s a, IsZPow b (P.gPos v s (A v : Matrix _ _ _) a a)) :
    ∃ c : Kf, IsZPow b c ∧ P.natAct A⁻¹ (EV P) = c • EV P := by sorry

alias «Formalism».«BasicNotions».«Examples₂».«NZ».«natAct_inv_lowT» := P2M_Formalism_BasicNotions_Examples__NZ_natAct_inv_lowT_108c9e2ede16
