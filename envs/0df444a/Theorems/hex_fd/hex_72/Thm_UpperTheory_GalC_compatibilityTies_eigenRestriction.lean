-- Prove2me | Theorems.hex_fd.hex_72.Thm_UpperTheory_GalC_compatibilityTies_eigenRestriction
-- name    : UpperTheory.GalC.compatibilityTies_eigenRestriction
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T02:37:05.299527+00:00
-- url     : https://prove2.me/theorems/fd720bf5-5a1d-5fee-abf2-b62354e9afbc
-- title:
--   Gal C: compatibility Ties eigen Restriction
-- statement:
--   The Gal C construction uses the compatibility Ties eigen Restriction property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/HeckeGaloisCriteria/CompatibilityTiesEigenRestriction.lean#L86-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/HeckeGaloisCriteria/CompatibilityTiesEigenRestriction.lean#L86-L88

import Definitions.hex_63.hex_96.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_HeckeGaloisCriteria_OptInEqSome
import Definitions.hex_ab.hex_4f.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_HeckeGaloisCriteria_CompatibilityTiesEigenRestriction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperTheory UpperTheory.GalC
open Formalism Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal NumberField IsDedekindDomain Polynomial Alg
variable {D : D7} (c : CutD D)

theorem UpperTheory.GalC.compatibilityTies_eigenRestriction (h : Tie4 D) : Tie4 (cut D c) := by sorry
