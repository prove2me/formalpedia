-- Prove2me | Theorems.hex_e1.hex_6e.Thm_GlobalTheory_T_smooth_scheme_stalks_domains
-- name    : GlobalTheory.T.smooth_scheme_stalks_domains
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T10:18:46.708171+00:00
-- url     : https://prove2.me/theorems/e16e4050-fab5-538b-912b-fb7248bb73f1
-- title:
--   T: smooth scheme stalks domains
-- statement:
--   The T construction uses the smooth scheme stalks domains property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/SmoothSchemeStalksDomainsStatement.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/SmoothSchemeStalksDomainsStatement.lean#L10-L11

import Mathlib
import Definitions.hex_d3.hex_38.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SmoothSchemeStalksDomains
import Mathlib
import Definitions.hex_9b.hex_49.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsSncPatchRat
import Definitions.hex_bf.hex_f0.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_EmbedsGeneric
import Definitions.hex_f8.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_BlowupProjections_BlowupProjStatement
import Definitions.hex_e2.hex_85.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SmoothSchemeStalksDomainsStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.SncBase
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.smooth_scheme_stalks_domains : ∀ (K : Type) [Field K] (e : ℕ) (X : Scheme.{0}) (g : X ⟶ Sp K), SmoothOfRelativeDimension e g → ∀ x : X, IsDomain (X.presheaf.stalk x) := by sorry
