-- Prove2me | Theorems.hex_eb.hex_63.Thm_RootFieldNumerics_RF_tauIn_injective
-- name    : RootFieldNumerics.RF.tauIn_injective
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T16:26:47.86213+00:00
-- url     : https://prove2.me/theorems/eb6353ab-98f1-5d22-9399-e8677368a524
-- title:
--   RF: tau In injective
-- statement:
--   The RF construction uses the tau In injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/FlagImmersions/TauInInjective.lean#L18-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/FlagImmersions/TauInInjective.lean#L18-L23

import Definitions.hex_6e.hex_69.Def_Development_WeilBound_CoreStatements_FlagImmersions_SpecMapFactorisation
import Definitions.hex_08.hex_a8.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CptFlatInputsOfPropZ
import Definitions.hex_20.hex_3c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsFlatHermHodgeCptConst
import Definitions.hex_f1.hex_ac.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PropZProvedStatement
import Definitions.hex_29.hex_01.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeTateFreeCmTypeWeightStatement
import Definitions.hex_9f.hex_33.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsSandwichOfHodgeTateFreeStatement
import Definitions.hex_2b.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ComplexPointExistsUniqueEmbeddingStatement
import Definitions.hex_a3.hex_4d.Def_Development_WeilBound_CoreStatements_FlagImmersions_TauInInjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField IsDedekindDomain MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Fl
open RootFieldNumerics RootFieldNumerics.RF
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H}

theorem RootFieldNumerics.RF.tauIn_injective {l : Level H} (c : Coeff l) (τ : E →+* ℂ) : Function.Injective (tauIn c τ) := by sorry
