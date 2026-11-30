-- Prove2me | Theorems.hex_f9.hex_7e.Thm_P2M_GlobalTheory_CompanionTheory_Ar_SpecStalkMap_hom_ext__9e0b648e1051
-- name    : P2M_GlobalTheory_CompanionTheory_Ar_SpecStalkMap_hom_ext__9e0b648e1051
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T10:58:01.398718+00:00
-- url     : https://prove2.me/theorems/f97e312a-7675-5947-a2e3-15af7430f2d5
-- title:
--   P2 M Global Theory Companion Theory Ar Spec Stalk Map hom ext  9e0b648e1051: P2 M Global Theory Companion Theory Ar Spec Stalk Map hom ext  9e0b648e1051
-- statement:
--   The P2 M Global Theory Companion Theory Ar Spec Stalk Map hom ext  9e0b648e1051 construction uses the P2 M Global Theory Companion Theory Ar Spec Stalk Map hom ext  9e0b648e1051 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HomogeneousNonvanishing/TwistedGramMatricesMatch.lean#L46-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HomogeneousNonvanishing/TwistedGramMatricesMatch.lean#L46-L48

import Mathlib
import Definitions.hex_cd.hex_b2.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_HodgeComparisonCompatibility
import Definitions.hex_5d.hex_7b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CodimOneGramTwistAgreeStatement
import Definitions.hex_24.hex_d3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeCptInteriorIffStatement
import Definitions.hex_7d.hex_f4.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_EqOfEqGenericProjectiveStatement
import Definitions.hex_4d.hex_89.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_TwPhiF
import Definitions.hex_0a.hex_96.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_EventuallyOneTmulAdicIntegralCoords
import Definitions.hex_db.hex_7c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabComp
import Definitions.hex_ce.hex_b7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_PullCub
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_1f.hex_24.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_LawsProved
import Definitions.hex_b4.hex_cc.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_TwistedGramMatricesMatch
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.SpecStalkMap
open AlgebraicGeometry CategoryTheory Limits NumberField ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}

theorem P2M_GlobalTheory_CompanionTheory_Ar_SpecStalkMap_hom_ext__9e0b648e1051 {S S' : Scheme.{0}} {t' : SAB H S'} {t : SAB H S} {f : S' ⟶ S} (m : SABMap t' t f)
    {W : Scheme.{0}} {k l : W ⟶ t'.G.left} (h0 : k ≫ m.φ = l ≫ m.φ) (h1 : k ≫ t'.G.hom = l ≫ t'.G.hom) : k = l := by sorry

alias «GlobalTheory».«CompanionTheory».«Ar».«SpecStalkMap».«hom_ext'» := P2M_GlobalTheory_CompanionTheory_Ar_SpecStalkMap_hom_ext__9e0b648e1051
