-- Prove2me | Theorems.hex_f0.hex_c2.Thm_UpperTheory_GalS_om_pow
-- name    : UpperTheory.GalS.om_pow
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:36:07.126707+00:00
-- url     : https://prove2.me/theorems/f0c2c8e8-c111-58b8-a460-0e0cc5c11007
-- title:
--   Gal S: om pow
-- statement:
--   The Gal S construction uses the om pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/TypeConditions/CardRootsBar.lean#L49-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/TypeConditions/CardRootsBar.lean#L49-L62

import Definitions.hex_73.hex_71.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TypeConditions_AutomorphicGaloisAdmissible
import Definitions.hex_55.hex_7d.Def_Formalism_SharpRestriction_LevelLetterCocycles_PairedCharacterCondition
import Definitions.hex_b4.hex_3e.Def_Development_DiscreteGroups_GlobalIrreducibility_DzBigDef
import Definitions.hex_6e.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_EigenvalueCoprimeConjugation
import Definitions.hex_a4.hex_53.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AdmissibleBranchingIffIsBranching
import Definitions.hex_80.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TypeLocalGlobal
import Definitions.hex_bb.hex_54.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TypeParameterSquarefree
import Definitions.hex_e9.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemZpowersOfTameGen
import Definitions.hex_1e.hex_32.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TypeConditions_CardRootsBar
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.BasicNotions Formalism.MainNotions.N NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial
noncomputable section
open UpperTheory UpperTheory.GalS

theorem UpperTheory.GalS.om_pow {D : D7} (P : PairedCharacterCondition.Pend D) (k : Fin 2) (w : PlE D.host) {γ : GE D.nd}
    (hγ : γ ∈ Ine (F := D.host.E) (D.nd.plOm.1 w)) {x : Fb (D.host.g k) (D.host.g_prime k)} (hx : x ≠ 0) (n : ℕ) (h : x ^ n = 1) :
    P.om k w x γ ^ n = 1 := by sorry
