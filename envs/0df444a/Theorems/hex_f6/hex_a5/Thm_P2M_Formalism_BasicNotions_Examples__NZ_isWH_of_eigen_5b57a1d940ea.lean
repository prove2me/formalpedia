-- Prove2me | Theorems.hex_f6.hex_a5.Thm_P2M_Formalism_BasicNotions_Examples__NZ_isWH_of_eigen_5b57a1d940ea
-- name    : P2M_Formalism_BasicNotions_Examples__NZ_isWH_of_eigen_5b57a1d940ea
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T03:55:38.701104+00:00
-- url     : https://prove2.me/theorems/f6a58983-6dab-537e-acfa-6fd000d7e819
-- title:
--   P2 M Formalism Basic Notions Examples  NZ is WH of eigen 5b57a1d940ea: P2 M Formalism Basic Notions Examples  NZ is WH of eigen 5b57a1d940ea
-- statement:
--   The P2 M Formalism Basic Notions Examples  NZ is WH of eigen 5b57a1d940ea construction uses the P2 M Formalism Basic Notions Examples  NZ is WH of eigen 5b57a1d940ea property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZLevE.lean#L67-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZLevE.lean#L67-L80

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

theorem P2M_Formalism_BasicNotions_Examples__NZ_isWH_of_eigen_5b57a1d940ea (e E : P.Xsp) (hE0 : E ≠ 0) (hE : IsWeightedHomogeneous (om P) E (LamTot P))
    (t : Fin P.nV → Fin (P.m + 1) → Kf)
    (he : ∀ v0 a0, P.subst (Gtor P v0 a0) e = t v0 a0 • e) (hEt : ∀ v0 a0, P.subst (Gtor P v0 a0) E = t v0 a0 • E) :
    IsWeightedHomogeneous (om P) e (LamTot P) := by sorry

alias «Formalism».«BasicNotions».«Examples₂».«NZ».«isWH_of_eigen» := P2M_Formalism_BasicNotions_Examples__NZ_isWH_of_eigen_5b57a1d940ea
