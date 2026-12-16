-- Prove2me | Theorems.hex_f4.hex_c6.Thm_GlobalTheory_NormFam_finite_algHom
-- name    : GlobalTheory.NormFam.finite_algHom
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T19:28:20.343488+00:00
-- url     : https://prove2.me/theorems/f4c66ad8-27fd-5594-a619-aece84f63293
-- title:
--   Norm Fam: finite alg Hom
-- statement:
--   The Norm Fam construction uses the finite alg Hom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsHomogeneousInvariantsNorms.lean#L54-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsHomogeneousInvariantsNorms.lean#L54-L72

import Definitions.hex_41.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsFlagFrame
import Definitions.hex_c8.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsHomogeneousInvariantsNorms
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.Geo GlobalTheory.Toroidal GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.LocM GlobalTheory.TrueGeo GlobalTheory.Cartier GlobalTheory.ProjVar
open Formalism.MainNotions.DIV.Cons (intO)
open GlobalTheory.LineNorm MonObj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.NormFam

theorem GlobalTheory.NormFam.finite_algHom (A A' E : Type) [CommRing A] [IsDomain A] [CommRing A'] [IsDomain A']
    [Algebra A A'] [Module.Finite A A'] [Field E] [Algebra A E] [Module.IsTorsionFree A A']
    [Module.IsTorsionFree A E] :
    Finite (A' →ₐ[A] E) := by sorry
