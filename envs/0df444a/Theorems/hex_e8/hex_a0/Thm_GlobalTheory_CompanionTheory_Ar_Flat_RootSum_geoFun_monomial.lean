-- Prove2me | Theorems.hex_e8.hex_a0.Thm_GlobalTheory_CompanionTheory_Ar_Flat_RootSum_geoFun_monomial
-- name    : GlobalTheory.CompanionTheory.Ar.Flat.RootSum.geoFun_monomial
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T10:15:00.624727+00:00
-- url     : https://prove2.me/theorems/e8a0bb34-0aad-5b76-95c4-fde89eac6ea4
-- title:
--   Root Sum: geo Fun monomial
-- statement:
--   The Root Sum construction uses the geo Fun monomial property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/RootFlatPushforwardGeoFun.lean#L28-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/RootFlatPushforwardGeoFun.lean#L28-L30

import Mathlib
import Definitions.hex_7f.hex_ff.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_PropFTop
import Definitions.hex_83.hex_e9.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IntersectionFamilyMultilinearStatement
import Definitions.hex_35.hex_68.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ArMonoAddSingle
import Definitions.hex_cc.hex_b2.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_MonoLinesLineSmooth
import Definitions.hex_d3.hex_8b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RootFlatPushforwardGeoFun
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial NumberField Filter Topology ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I2 GlobalTheory.CompanionTheory.Ar.Top GlobalTheory.CompanionTheory.Ar.Flat
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.RootSum

theorem GlobalTheory.CompanionTheory.Ar.Flat.RootSum.geoFun_monomial {Ψ : Type} [Fintype Ψ] {N : ℕ} (M : RootModel Ψ N)
    (m : Option (Ψ × Fin N) →₀ ℕ) : M.geoFun (monomial m 1) = M.geoMono m := by sorry
