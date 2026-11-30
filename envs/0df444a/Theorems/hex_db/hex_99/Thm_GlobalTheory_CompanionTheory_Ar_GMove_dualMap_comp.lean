-- Prove2me | Theorems.hex_db.hex_99.Thm_GlobalTheory_CompanionTheory_Ar_GMove_dualMap_comp
-- name    : GlobalTheory.CompanionTheory.Ar.GMove.dualMap_comp
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T09:40:46.927272+00:00
-- url     : https://prove2.me/theorems/db99226f-527e-5e2b-8f1e-ff0b2f16abdf
-- title:
--   GMove: dual Map comp
-- statement:
--   The GMove construction uses the dual Map comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/LieModelBaseChangeIsoCompat.lean#L23-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/LieModelBaseChangeIsoCompat.lean#L23-L24

import Mathlib
import Definitions.hex_cd.hex_b2.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_HodgeComparisonCompatibility
import Definitions.hex_b3.hex_ba.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeInnerProductPullbackIffStatement
import Definitions.hex_51.hex_17.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelBaseChangeIsoCompat
import Theorems.hex_39.hex_0d.Thm_GlobalTheory_CompanionTheory_Ar_IsCtrOf_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar
open MonoidalCategory CartesianMonoidalCategory MonObj
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.GMove
variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]

theorem GlobalTheory.CompanionTheory.Ar.GMove.dualMap_comp (f : R →+* S) (g : S →+* T) : dualMap (g.comp f) = (dualMap g).comp (dualMap f) := by sorry
