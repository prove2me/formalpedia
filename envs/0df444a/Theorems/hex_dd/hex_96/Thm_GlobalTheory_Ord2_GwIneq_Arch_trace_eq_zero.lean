-- Prove2me | Theorems.hex_dd.hex_96.Thm_GlobalTheory_Ord2_GwIneq_Arch_trace_eq_zero
-- name    : GlobalTheory.Ord2.GwIneq.Arch.trace_eq_zero
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-18T14:58:45.240261+00:00
-- url     : https://prove2.me/theorems/dd963c1c-e753-5e76-af8b-3388789e31ad
-- title:
--   Arch: trace eq zero
-- statement:
--   The Arch construction uses the trace eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ArchimedeanInvariantsCard.lean#L21-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ArchimedeanInvariantsCard.lean#L21-L28

import Mathlib
import Definitions.hex_33.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ContinuousMatQApply
import Definitions.hex_59.hex_81.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SelNZero
import Definitions.hex_ed.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsUnitOfForallMaximal
import Definitions.hex_4e.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ArchimedeanInvariantsCard
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_5f.hex_33.Thm_Formalism_HermitianLattices_Ext_L3_HU_Ent_det
import Theorems.hex_98.hex_c6.Thm_GlobalTheory_GLp_ParInd_InQ_det
import Theorems.hex_fd.hex_09.Thm_GlobalTheory_GalOfCusp_IsConjDual_trace
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV GlobalTheory.Ord2 GlobalTheory.Ord2.GwIneq
open scoped Matrix
open GlobalTheory GlobalTheory.Ord2 GlobalTheory.Ord2.GwIneq GlobalTheory.Ord2.GwIneq.Arch

theorem GlobalTheory.Ord2.GwIneq.Arch.trace_eq_zero {R : Type} [CommRing R] (X : Matrix (Fin 2) (Fin 2) R) (hXX : X * X = 1)
    (hdet : X.det = -1) : X.trace = 0 := by sorry
