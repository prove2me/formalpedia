-- Prove2me | Theorems.hex_e1.hex_e0.Thm_UpperTheory_finiteType_domain_extension_point
-- name    : UpperTheory.finiteType_domain_extension_point
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-18T06:51:30.943123+00:00
-- url     : https://prove2.me/theorems/e1e069e6-7370-57f0-87d9-ef0b6e3b6994
-- title:
--   Upper Theory: finite Type domain extension point
-- statement:
--   The Upper Theory construction uses the finite Type domain extension point property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/FiniteTypeDomainExtensionPoint.lean#L54-L157
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/FiniteTypeDomainExtensionPoint.lean#L54-L157

import Mathlib
import Definitions.hex_1f.hex_bb.Def_Development_AutomorphicArithmetic_LocalEmbeddings_VertCmp
import Definitions.hex_1c.hex_03.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsExtPlaceOfNeZeroMaximalStatement
import Definitions.hex_67.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RegularOfValuationBoundedAtPoints
import Definitions.hex_77.hex_18.Def_Development_AutomorphicArithmetic_DivisorFrames_FiniteTypeDomainExtensionPoint
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry IsLocalRing NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj
open GlobalTheory GlobalTheory.Cartier GlobalTheory.CechPic GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.Vert GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.LocM GlobalTheory.Toroidal
open GlobalTheory.VertCmp
open scoped Classical

theorem UpperTheory.finiteType_domain_extension_point :
    ∀ (F : Type) [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F)) (F' : Type) [Field F'] [NumberField F'] (ε : F →+* F') (O : ValuationSubring F') [IsDiscreteValuationRing O] (b : 𝓞 F →+* O), IsUp v ε O b → ∀ (R : Type) [CommRing R] [IsDomain R] [Algebra O R] [Algebra.FiniteType O R] [CharZero R] (𝔫 : Ideal R), 𝔫 ≠ ⊤ → (∀ a ∈ maximalIdeal O, algebraMap O R a ∈ 𝔫) → ∀ g : R, g ≠ 0 → ∃ (e : TrueGeo.Ext v) (φ : R →+* e.O), (∀ a : 𝓞 F, ((φ (algebraMap O R (b a)) : e.O) : AlgebraicClosure F) = algebraMap F (AlgebraicClosure F) (algebraMap (𝓞 F) F a)) ∧ (∀ r ∈ 𝔫, e.w ((φ r : e.O) : AlgebraicClosure F) < 1) ∧ φ g ≠ 0 := by sorry
