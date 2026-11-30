-- Prove2me | Theorems.hex_f6.hex_04.Thm_P2M_Formalism_MainNotions_BridgeLemma__generic_admissible_all_constants_0d10790402f4
-- name    : P2M_Formalism_MainNotions_BridgeLemma__generic_admissible_all_constants_0d10790402f4
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T03:59:56.791982+00:00
-- url     : https://prove2.me/theorems/f604b112-85ef-5cf6-b241-212044325f11
-- title:
--   P2 M Formalism Main Notions Bridge Lemma  generic admissible all constants 0d10790402f4: P2 M Formalism Main Notions Bridge Lemma  generic admissible all constants 0d10790402f4
-- statement:
--   The P2 M Formalism Main Notions Bridge Lemma  generic admissible all constants 0d10790402f4 construction uses the P2 M Formalism Main Notions Bridge Lemma  generic admissible all constants 0d10790402f4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/GenericAdmissibleAllConstants.lean#L337-L358
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/GenericAdmissibleAllConstants.lean#L337-L358

import Definitions.hex_a0.hex_c4.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_GenericCountAllConstants
import Definitions.hex_2a.hex_47.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_GenericAdmissibleAllConstants
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma₂
open NumberField Module Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt Formalism.MainNotions.BridgeLemma Formalism.HermitianLatticeCounting
open scoped ENNReal
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {eps : ℝ} (Fm : FamP eps)

theorem P2M_Formalism_MainNotions_BridgeLemma__generic_admissible_all_constants_0d10790402f4 (hCl : 1 ≤ sCl Fm) (Cg cb Cu cT CT C0 A : ℝ)
    (hE : ∀ x (i : Fm.Ix x) u u', SameTermEquivalence (Fm.D x i) u u')
    (h23 : PositionCountFamilyGeneric Fm Cg cb Cu cT CT C0 A) (hS : SublatticeMeanFamily Fm Cg cb Cu cT CT C0 A)
    (hG : GenericThetaWeakFamily Fm Cg cb Cu cT CT C0 A) :
    ∃ C₀ : ℝ, ∀ C ≥ C₀, OwnEv Fm fun C' Cl x i => ∀ u u',
      VanishingOnXAndXPlusMass.adm7 (Fm.D x i) (Fm.L x i) u u' C' Cl Cg cb Cu cT CT C0 A C := by sorry

alias «Formalism».«MainNotions».«BridgeLemma₂».«generic_admissible_all_constants» := P2M_Formalism_MainNotions_BridgeLemma__generic_admissible_all_constants_0d10790402f4
