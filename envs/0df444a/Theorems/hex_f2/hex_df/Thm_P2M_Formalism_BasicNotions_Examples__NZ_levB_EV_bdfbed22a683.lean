-- Prove2me | Theorems.hex_f2.hex_df.Thm_P2M_Formalism_BasicNotions_Examples__NZ_levB_EV_bdfbed22a683
-- name    : P2M_Formalism_BasicNotions_Examples__NZ_levB_EV_bdfbed22a683
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T03:55:42.610763+00:00
-- url     : https://prove2.me/theorems/f2df0b88-45fb-540f-9b66-4cba3040db3f
-- title:
--   P2 M Formalism Basic Notions Examples  NZ lev B EV bdfbed22a683: P2 M Formalism Basic Notions Examples  NZ lev B EV bdfbed22a683
-- statement:
--   The P2 M Formalism Basic Notions Examples  NZ lev B EV bdfbed22a683 construction uses the P2 M Formalism Basic Notions Examples  NZ lev B EV bdfbed22a683 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZLevH.lean#L71-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZLevH.lean#L71-L76

import Definitions.hex_ba.hex_3d.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZLevG
import Definitions.hex_97.hex_f1.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_DeterminantTwistRowActionMem
import Definitions.hex_7c.hex_41.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZLevH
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

theorem P2M_Formalism_BasicNotions_Examples__NZ_levB_EV_bdfbed22a683 (γ : ↥(Γsub P hp)) : ∃ z : ℤ, ((levB P hp).χ γ : O) • (levB P hp).actX γ (EV P) = (p : Kf) ^ z • EV P := by sorry

alias «Formalism».«BasicNotions».«Examples₂».«NZ».«levB_EV» := P2M_Formalism_BasicNotions_Examples__NZ_levB_EV_bdfbed22a683
