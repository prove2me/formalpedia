-- Prove2me | Theorems.hex_dd.hex_fa.Thm_GlobalTheory_StringRepresentationDecomposition_local_global_compat_of_adm
-- name    : GlobalTheory.StringRepresentationDecomposition.local_global_compat_of_adm
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-05T19:05:24.56518+00:00
-- url     : https://prove2.me/theorems/ddfaaa17-8eff-528c-a9e8-af29f39873f7
-- title:
--   String Representation Decomposition: local global compat of adm
-- statement:
--   The String Representation Decomposition construction uses the local global compat of adm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/LocalGlobalCompatibility.lean#L7-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/LocalGlobalCompatibility.lean#L7-L22

import Mathlib
import Definitions.hex_0f.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_HeckeCharEqOfLAdicRealisation
import Definitions.hex_23.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsGaloisRepBaseChange
import Definitions.hex_97.hex_09.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GaloisRepUniqueBaseChange
import Definitions.hex_ee.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LocalGlobalCompatibility
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.ConjugateSelfDual Formalism.MainNotions Formalism.MainNotions.N Polynomial NumberField IsDedekindDomain ReciprocityTheory.Gal GlobalTheory.StringRepresentationDecomposition

theorem GlobalTheory.StringRepresentationDecomposition.local_global_compat_of_adm : ∀ D : D7, SumRepresentations.AdmA D → LGC D := by sorry
