-- Prove2me | Theorems.hex_f6.hex_e1.Thm_P2M_Formalism_BasicNotions_Examples__NZ_monicOf_eq_iff_3e19d0918942
-- name    : P2M_Formalism_BasicNotions_Examples__NZ_monicOf_eq_iff_3e19d0918942
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T23:00:59.648053+00:00
-- url     : https://prove2.me/theorems/f6e12819-a26b-5364-850f-cbfa3c6da5d6
-- title:
--   P2 M Formalism Basic Notions Examples  NZ monic Of eq iff 3e19d0918942: P2 M Formalism Basic Notions Examples  NZ monic Of eq iff 3e19d0918942
-- statement:
--   The P2 M Formalism Basic Notions Examples  NZ monic Of eq iff 3e19d0918942 construction uses the P2 M Formalism Basic Notions Examples  NZ monic Of eq iff 3e19d0918942 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZTypeL.lean#L45-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZTypeL.lean#L45-L53

import Definitions.hex_06.hex_20.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZTypeH
import Definitions.hex_9a.hex_91.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZTypeL
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Examples₂ Formalism.BasicNotions.Examples₂.NZ
open Formalism.BasicNotions NumberField IsDedekindDomain Polynomial
attribute [local instance] neZero_g fact_g Classical.propDecidable
variable {R : Ranks} (H : Host R)
variable (K : Type) [Field K] [CharZero K]
variable (Lb : Lbl H) (what₂ : Rows.Data R) (h : NHyp H what₂)

theorem P2M_Formalism_BasicNotions_Examples__NZ_monicOf_eq_iff_3e19d0918942 {k : Fin 2} (f : (ZMod (H.g k))[X]) (hm : f.Monic) (hd : f.natDegree = R.r)
    (a : Fin R.r → ZMod (H.g k)) : Formalism.CyclotomicNorms.monicOf a = f ↔ a = fun i : Fin R.r => f.coeff i := by sorry

alias «Formalism».«BasicNotions».«Examples₂».«NZ».«monicOf_eq_iff» := P2M_Formalism_BasicNotions_Examples__NZ_monicOf_eq_iff_3e19d0918942
