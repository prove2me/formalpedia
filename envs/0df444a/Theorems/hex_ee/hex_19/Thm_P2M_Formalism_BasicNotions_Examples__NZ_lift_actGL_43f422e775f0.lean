-- Prove2me | Theorems.hex_ee.hex_19.Thm_P2M_Formalism_BasicNotions_Examples__NZ_lift_actGL_43f422e775f0
-- name    : P2M_Formalism_BasicNotions_Examples__NZ_lift_actGL_43f422e775f0
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T23:01:07.899159+00:00
-- url     : https://prove2.me/theorems/ee19cc98-3460-55d8-b55d-04b9e6138361
-- title:
--   P2 M Formalism Basic Notions Examples  NZ lift act GL 43f422e775f0: P2 M Formalism Basic Notions Examples  NZ lift act GL 43f422e775f0
-- statement:
--   The P2 M Formalism Basic Notions Examples  NZ lift act GL 43f422e775f0 construction uses the P2 M Formalism Basic Notions Examples  NZ lift act GL 43f422e775f0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZTypeL.lean#L137-L142
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZTypeL.lean#L137-L142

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
variable (V : Type) [AddCommGroup V] [Module K V]

theorem P2M_Formalism_BasicNotions_Examples__NZ_lift_actGL_43f422e775f0 (ht : THyp H) :
    MonoidAlgebra.lift K (Module.End K V) (G0g (ndG H Lb what₂ h))
      (LinearEquiv.automorphismGroup.toLinearMapMonoidHom.comp (actGL H K Lb what₂ h V)) (e0L H Lb what₂ h K) = 1 := by sorry

alias «Formalism».«BasicNotions».«Examples₂».«NZ».«lift_actGL» := P2M_Formalism_BasicNotions_Examples__NZ_lift_actGL_43f422e775f0
