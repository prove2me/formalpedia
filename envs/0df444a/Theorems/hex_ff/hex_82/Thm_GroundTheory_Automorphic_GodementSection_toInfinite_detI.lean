-- Prove2me | Theorems.hex_ff.hex_82.Thm_GroundTheory_Automorphic_GodementSection_toInfinite_detI
-- name    : GroundTheory.Automorphic.GodementSection.toInfinite_detI
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T10:24:24.452664+00:00
-- url     : https://prove2.me/theorems/ff8293b2-ef35-5b01-ac0c-74895f72f196
-- title:
--   Godement Section: to Infinite det I
-- statement:
--   The Godement Section construction uses the to Infinite det I property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GodementSectionSplit.lean#L85-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GodementSectionSplit.lean#L85-L91

import Mathlib
import Definitions.hex_10.hex_71.Def_GroundTheory_AutomorphicForms_GL2_GodementSection
import Definitions.hex_87.hex_5c.Def_GroundTheory_GlobalFields_TateThesis_HeckeCharRayClass
import Definitions.hex_06.hex_2d.Def_GroundTheory_AutomorphicForms_GL2_GodementSectionSplit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology NumberField.mixedEmbedding
open scoped NumberField.AdeleRing SchwartzMap Classical
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.GodementSection
open GroundTheory.Global GroundTheory.Automorphic.Adele2 IdeleGroup
noncomputable section
variable {K : Type*} [Field K] [NumberField K]

theorem GroundTheory.Automorphic.GodementSection.toInfinite_detI (g : GL (Fin 2) 𝔸[K]) :
    toInfinite K (detI g) = Matrix.GeneralLinearGroup.det (AdelicGLn.prodEquiv K 2 g).1 := by sorry
