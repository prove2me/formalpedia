-- Prove2me | Theorems.hex_f7.hex_3e.Thm_PositivityTheory_HtPt_Cg_stalk_jet
-- name    : PositivityTheory.HtPt.Cg.stalk_jet
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T10:46:48.794941+00:00
-- url     : https://prove2.me/theorems/f73e3868-4094-5c06-9112-324c3122439e
-- title:
--   Cg: stalk jet
-- statement:
--   The Cg construction uses the stalk jet property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/JetOfMono.lean#L90-L122
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/JetOfMono.lean#L90-L122

import Definitions.hex_f5.hex_30.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ToFirst
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_7a.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_ExistsPowEqFractionRingOfPderivEqZero
import Definitions.hex_64.hex_70.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_IsLocalRingOfAug
import Definitions.hex_3c.hex_76.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_TjEqZeroIff
import Definitions.hex_f2.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsUnitCharts
import Definitions.hex_09.hex_f4.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_FBIdJet
import Definitions.hex_fc.hex_75.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_JetOfMono
import Theorems.hex_b7.hex_b6.Thm_GlobalTheory_StalkJet_stalk_jet

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1 GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Cg
open IsLocalRing
variable {k : Type} [Field k] {Z : Scheme.{0}} {π : Z ⟶ Sp k} {κ : Type}

theorem PositivityTheory.HtPt.Cg.stalk_jet {e : Sp k ⟶ Z} (he : e ≫ π = 𝟙 _) {m : ℕ} {x : Sp (Jet k κ m) ⟶ Z} (hu : UnivJet π e x)
    (hx : x ≫ π = spMap (algebraMap k _))
    (hxa : spMap ((jetAug : Jet k κ m →ₐ[k] k) : Jet k κ m →+* k) ≫ x = e)
    (b : Z) (hb : e (closedPoint k) = b) [alg : Algebra k (Z.presheaf.stalk b)]
    (hs : Z.fromSpecStalk b ≫ π = spMap (algebraMap k (Z.presheaf.stalk b))) :
    ∃ τ : Z.presheaf.stalk b →ₐ[k] Jet k κ m,
      spMap (τ : Z.presheaf.stalk b →+* Jet k κ m) ≫ Z.fromSpecStalk b = x ∧ Function.Surjective τ ∧
        ∀ a, τ a = 0 ↔ a ∈ maximalIdeal (Z.presheaf.stalk b) ^ (m + 1) := by sorry
