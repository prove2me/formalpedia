-- Prove2me | Theorems.hex_ff.hex_c2.Thm_P2M_GroundTheory_Arith_SchemeCoh_H__Linear_apply_805431d5b923
-- name    : P2M_GroundTheory_Arith_SchemeCoh_H__Linear_apply_805431d5b923
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T08:30:24.743161+00:00
-- url     : https://prove2.me/theorems/ffc28859-53cc-5f07-9a35-d44e5ad891b8
-- title:
--   P2 M Ground Theory Arith Scheme Coh H  Linear apply 805431d5b923: P2 M Ground Theory Arith Scheme Coh H  Linear apply 805431d5b923
-- statement:
--   The P2 M Ground Theory Arith Scheme Coh H  Linear apply 805431d5b923 construction uses the P2 M Ground Theory Arith Scheme Coh H  Linear apply 805431d5b923 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/ProjectiveCohomology/SerrePAux.lean#L97-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/ProjectiveCohomology/SerrePAux.lean#L97-L98

import Mathlib
import Definitions.hex_42.hex_28.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_GlobalGen
import Definitions.hex_8d.hex_b6.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_PSpaceFinite
import Definitions.hex_06.hex_c4.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_ModulesAbExact
import Definitions.hex_8c.hex_1a.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_SheafH
import Definitions.hex_ef.hex_8e.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_CechNaturality_CechFunctor
import Definitions.hex_9b.hex_13.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_SerrePAux
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Arith GroundTheory.Arith.SchemeCoh
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Limits MonoidalCategory
  MvPolynomial
universe w' u
attribute [local instance] MvPolynomial.gradedAlgebra
noncomputable section
variable {X : Scheme.{u}}
variable [HasExt.{w'} (Sheaf (Opens.grothendieckTopology X.toTopCat) AddCommGrpCat.{u})]
  (A : Type*) [CommRing A] [Algebra A Γ(X, ⊤)]
  {S : ShortComplex X.Modules} (hS : (abSC S).ShortExact)

theorem P2M_GroundTheory_Arith_SchemeCoh_H__Linear_apply_805431d5b923 (p : ℕ) (x : Sheaf.H.{w'} (modulesAb S.X₃) p) :
    H.δLinear A hS p x = H.δ hS p (p + 1) rfl x := by sorry

alias «GroundTheory».«Arith».«SchemeCoh».«H».«δLinear_apply» := P2M_GroundTheory_Arith_SchemeCoh_H__Linear_apply_805431d5b923
