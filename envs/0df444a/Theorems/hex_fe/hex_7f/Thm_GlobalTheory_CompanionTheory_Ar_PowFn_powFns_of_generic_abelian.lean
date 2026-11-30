-- Prove2me | Theorems.hex_fe.hex_7f.Thm_GlobalTheory_CompanionTheory_Ar_PowFn_powFns_of_generic_abelian
-- name    : GlobalTheory.CompanionTheory.Ar.PowFn.powFns_of_generic_abelian
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T10:17:55.98171+00:00
-- url     : https://prove2.me/theorems/fe7f7e4c-bb39-5f74-a206-15ced0f1d92e
-- title:
--   Pow Fn: pow Fns of generic abelian
-- statement:
--   The Pow Fn construction uses the pow Fns of generic abelian property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/PowFnsOfAbelianGeneric.lean#L12-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/PowFnsOfAbelianGeneric.lean#L12-L13

import Definitions.hex_f5.hex_30.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ToFirst
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_27.hex_2d.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_BasicOpenEqBotOfField
import Definitions.hex_86.hex_4b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PowFnsOfAbelianGeneric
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PowFn

theorem GlobalTheory.CompanionTheory.Ar.PowFn.powFns_of_generic_abelian : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (X0 : Scheme.{0}) (t : SAB H X0), IsReduced X0 → IsLocallyNoetherian X0 → (∀ z : X0, (∀ z' : X0, z' ⤳ z → z' = z) → z ∈ abLocus t.G) → PowFns t := by sorry
