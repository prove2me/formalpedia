-- Prove2me | Theorems.hex_e3.hex_d9.Thm_GlobalTheory_ExpCancel_isLocalHom_incl
-- name    : GlobalTheory.ExpCancel.isLocalHom_incl
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-10T13:26:00.220391+00:00
-- url     : https://prove2.me/theorems/e3d9fc55-289d-535c-b27a-603739c8e141
-- title:
--   Exp Cancel: is Local Hom incl
-- statement:
--   The Exp Cancel construction uses the is Local Hom incl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SquareZeroInclusionHomExt.lean#L24-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SquareZeroInclusionHomExt.lean#L24-L43

import Mathlib
import Definitions.hex_16.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MulCoeEqZero
import Definitions.hex_f2.hex_19.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_FormallyUnramifiedOfTangentMapInjective
import Definitions.hex_81.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SquareZeroInclusionHomExt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory Formalism.L2.Pj GlobalTheory.Serre GlobalTheory.RayEv GlobalTheory.ExpUniqCh0
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.ExpCancel

theorem GlobalTheory.ExpCancel.isLocalHom_incl {S : Type} [Field S] {A : Type} [CommRing A] [Algebra S A] [IsLocalRing A]
    (J : Ideal A) [Module Sᵐᵒᵖ J] [IsCentralScalar S J] (hJ : J ^ 2 = ⊥) :
    IsLocalHom (incl (S := S) J hJ).toRingHom := by sorry
