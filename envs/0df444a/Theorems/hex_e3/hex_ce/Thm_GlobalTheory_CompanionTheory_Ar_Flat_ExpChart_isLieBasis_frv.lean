-- Prove2me | Theorems.hex_e3.hex_ce.Thm_GlobalTheory_CompanionTheory_Ar_Flat_ExpChart_isLieBasis_frv
-- name    : GlobalTheory.CompanionTheory.Ar.Flat.ExpChart.isLieBasis_frv
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T09:40:56.733447+00:00
-- url     : https://prove2.me/theorems/e3cef651-6d9f-488b-84dd-e285a7004aee
-- title:
--   Exp Chart: is Lie Basis frv
-- statement:
--   The Exp Chart construction uses the is Lie Basis frv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/DerivationVanishingConstants.lean#L49-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/DerivationVanishingConstants.lean#L49-L84

import Mathlib
import Definitions.hex_a7.hex_e3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_OneLeftSpMap
import Definitions.hex_11.hex_d9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_PushRProdPtsResP
import Definitions.hex_3b.hex_b9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsLieBasisBaseChange
import Definitions.hex_cf.hex_91.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_DerivationVanishingConstants
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl GlobalTheory.CompanionTheory.Ar.Flat Filter Topology Metric
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.ExpChart
open GlobalTheory.HolHom
variable {R : Type} [CommRing R] {G : Over (Sp R)} [GrpObj G] {g : ℕ}

theorem GlobalTheory.CompanionTheory.Ar.Flat.ExpChart.isLieBasis_frv (M : LieModel G (𝟙 (Sp R)) (Fin g → R)) :
    IsLieBasis (fun a => frv M (Pi.single a 1)) := by sorry
