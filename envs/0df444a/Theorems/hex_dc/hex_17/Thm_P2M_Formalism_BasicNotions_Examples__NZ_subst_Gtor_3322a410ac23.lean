-- Prove2me | Theorems.hex_dc.hex_17.Thm_P2M_Formalism_BasicNotions_Examples__NZ_subst_Gtor_3322a410ac23
-- name    : P2M_Formalism_BasicNotions_Examples__NZ_subst_Gtor_3322a410ac23
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T16:05:34.970084+00:00
-- url     : https://prove2.me/theorems/dc17fc4f-15f4-520b-823f-1d453470dde7
-- title:
--   P2 M Formalism Basic Notions Examples  NZ subst Gtor 3322a410ac23: P2 M Formalism Basic Notions Examples  NZ subst Gtor 3322a410ac23
-- statement:
--   The P2 M Formalism Basic Notions Examples  NZ subst Gtor 3322a410ac23 construction uses the P2 M Formalism Basic Notions Examples  NZ subst Gtor 3322a410ac23 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZLevE.lean#L38-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZLevE.lean#L38-L46

import Definitions.hex_d6.hex_c3.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZLevD
import Definitions.hex_18.hex_5b.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZLevE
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
open Formalism.GradedWeylDivisibility Formalism.MainNotions.G
variable {p : ℕ} {O Kf : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field Kf] [Algebra O Kf]
  [CharZero Kf] (P : Places p O Kf)

theorem P2M_Formalism_BasicNotions_Examples__NZ_subst_Gtor_3322a410ac23 (v0 : Fin P.nV) (a0 : Fin (P.m + 1)) :
    P.subst (Gtor P v0 a0) = aeval fun x => C (if x.1 = v0 ∧ x.2.2.1 = a0 then (2 : Kf)⁻¹ else 1) * X x := by sorry

alias «Formalism».«BasicNotions».«Examples₂».«NZ».«subst_Gtor» := P2M_Formalism_BasicNotions_Examples__NZ_subst_Gtor_3322a410ac23
