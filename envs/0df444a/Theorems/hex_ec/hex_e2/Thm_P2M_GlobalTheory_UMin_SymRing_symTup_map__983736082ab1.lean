-- Prove2me | Theorems.hex_ec.hex_e2.Thm_P2M_GlobalTheory_UMin_SymRing_symTup_map__983736082ab1
-- name    : P2M_GlobalTheory_UMin_SymRing_symTup_map__983736082ab1
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T05:54:27.26057+00:00
-- url     : https://prove2.me/theorems/ece27eff-69b8-5060-bfdd-9baa8f589b15
-- title:
--   P2 M Global Theory UMin Sym Ring sym Tup map  983736082ab1: P2 M Global Theory UMin Sym Ring sym Tup map  983736082ab1
-- statement:
--   The P2 M Global Theory UMin Sym Ring sym Tup map  983736082ab1 construction uses the P2 M Global Theory UMin Sym Ring sym Tup map  983736082ab1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaSymmetricFunctionsMemNormalDomain.lean#L31-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaSymmetricFunctionsMemNormalDomain.lean#L31-L33

import Definitions.hex_24.hex_1d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SymTupOne
import Definitions.hex_c1.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaConstantsFunctionsFiniteFlatCoverStatement
import Definitions.hex_43.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaConstantListFieldExtensionEqUpToPermStatement
import Definitions.hex_7e.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DescendElementOfFieldEqualizerFaithfullyFlatStatement
import Definitions.hex_71.hex_89.Def_Development_AbelianVarietyTheory_Statements_TorsionEndomorphisms_EndDeterminedOnTorsion
import Definitions.hex_80.hex_22.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_MinSt2
import Definitions.hex_82.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaSymmetricFunctionsMemNormalDomain
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.ZM GlobalTheory.ZH GlobalTheory.UMin GlobalTheory.UPoinc GlobalTheory.Ex.OneGen
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.UMin GlobalTheory.UMin.SymRing

theorem P2M_GlobalTheory_UMin_SymRing_symTup_map__983736082ab1 {R R' : Type} [CommRing R] [CommRing R'] (i : R →+* R') {N : ℕ} (c : Fin N → R) (j : Fin N) :
    i (symTup c j) = symTup (fun a => i (c a)) j := by sorry

alias «GlobalTheory».«UMin».«SymRing».«symTup_map'» := P2M_GlobalTheory_UMin_SymRing_symTup_map__983736082ab1
