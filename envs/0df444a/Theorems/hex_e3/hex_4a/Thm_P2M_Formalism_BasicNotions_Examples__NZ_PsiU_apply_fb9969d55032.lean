-- Prove2me | Theorems.hex_e3.hex_4a.Thm_P2M_Formalism_BasicNotions_Examples__NZ_PsiU_apply_fb9969d55032
-- name    : P2M_Formalism_BasicNotions_Examples__NZ_PsiU_apply_fb9969d55032
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T23:01:49.173256+00:00
-- url     : https://prove2.me/theorems/e34a970c-6092-5ebb-96dd-a368ab9b3fa5
-- title:
--   P2 M Formalism Basic Notions Examples  NZ Psi U apply fb9969d55032: P2 M Formalism Basic Notions Examples  NZ Psi U apply fb9969d55032
-- statement:
--   The P2 M Formalism Basic Notions Examples  NZ Psi U apply fb9969d55032 construction uses the P2 M Formalism Basic Notions Examples  NZ Psi U apply fb9969d55032 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZTypeL.lean#L39-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZTypeL.lean#L39-L43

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

theorem P2M_Formalism_BasicNotions_Examples__NZ_PsiU_apply_fb9969d55032 (g : G0g (ndG H Lb what₂ h)) :
    ((PsiU H K Lb what₂ h g : Kˣ) : K) = ∏ kv : Ix (ndG H Lb what₂ h), ((psiU H K kv.1 kv.2 (g kv) : Kˣ) : K) := by sorry

alias «Formalism».«BasicNotions».«Examples₂».«NZ».«PsiU_apply» := P2M_Formalism_BasicNotions_Examples__NZ_PsiU_apply_fb9969d55032
