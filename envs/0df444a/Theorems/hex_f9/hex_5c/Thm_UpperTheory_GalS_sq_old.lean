-- Prove2me | Theorems.hex_f9.hex_5c.Thm_UpperTheory_GalS_sq_old
-- name    : UpperTheory.GalS.sq_old
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:37:09.994261+00:00
-- url     : https://prove2.me/theorems/f95ce356-582b-5a8c-9b59-a9be864999d5
-- title:
--   Gal S: sq old
-- statement:
--   The Gal S construction uses the sq old property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/TypeConditions/HubXTypePrimeConditions.lean#L8-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/TypeConditions/HubXTypePrimeConditions.lean#L8-L10

import Definitions.hex_c0.hex_11.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HubXTypePrimeConditions
import Definitions.hex_87.hex_93.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalGlobalCompatibilityAllStatement
import Definitions.hex_ca.hex_ed.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TypeConditions_TrivialLocalCondition
import Definitions.hex_ba.hex_6e.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TypeConditions_HubXTypePrimeConditions
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations Module
open UpperTheory UpperTheory.GalS

theorem UpperTheory.GalS.sq_old (D : D7) (i : D.nd.Loc) (r : D.nd.X i → (GE D.nd →* GL (Fin D.R.nV) (D.nd.O i))) (hG5 : SumRepresentations.ConclusionG5 D)
    (hHG : HG D.nd D.naut i) (hr : GoodR D.nd i r) (hLgc : GlobalTheory.HubX.LgcG D) (hDZ : GlobalTheory.HubX.DepthZeroG D) : PairedCharacterCondition.SetSQ i r := by sorry
