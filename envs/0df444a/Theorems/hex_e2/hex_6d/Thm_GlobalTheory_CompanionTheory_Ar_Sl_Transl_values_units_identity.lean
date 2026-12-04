-- Prove2me | Theorems.hex_e2.hex_6d.Thm_GlobalTheory_CompanionTheory_Ar_Sl_Transl_values_units_identity
-- name    : GlobalTheory.CompanionTheory.Ar.Sl.Transl.values_units_identity
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T00:19:57.901418+00:00
-- url     : https://prove2.me/theorems/e26d2299-730f-5337-845c-90820a84d98e
-- title:
--   Transl: values units identity
-- statement:
--   The Transl construction uses the values units identity property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ValuesIdentityPowerRelation.lean#L10-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ValuesIdentityPowerRelation.lean#L10-L39

import Mathlib
import Definitions.hex_fb.hex_73.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SumMulFG
import Definitions.hex_b3.hex_82.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ValuesIdentityPowerRelation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
open GroundTheory.Heights₂.Heights TensorProduct
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Sl GlobalTheory.CompanionTheory.Ar.Sl.Transl
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Sl GlobalTheory.CompanionTheory.Ar.Sl.Transl

theorem GlobalTheory.CompanionTheory.Ar.Sl.Transl.values_units_identity {G : Type*} [CommGroup G] (m N : ℕ)
    (Wk1 Wkz Wkx Wm1 Wmx A B up u0 e0 R R' Wo Wy bo bz : G)
    (h3 : A = bo * (bz ^ (N ^ 2))⁻¹ * Wy)
    (h4 : B = bo * (bo ^ (N ^ 2))⁻¹ * Wo)
    (h5 : R = bo * R')
    (h7 : Wkz * up ^ ((N * m) ^ 2) * (A ^ ((m ^ 2) ^ 2))⁻¹ =
      Wkx * u0 ^ ((N * m) ^ 2) * (B ^ ((m ^ 2) ^ 2))⁻¹)
    (h8 : Wkx * Wm1 ^ (N ^ 2) = Wk1 * Wmx ^ (N ^ 2))
    (h9 : u0 = e0 * (R ^ (m ^ 2))⁻¹)
    (h10 : e0 ^ (m ^ 2) * Wmx * Wm1⁻¹ * (R ^ (m ^ 2))⁻¹ = 1) :
    (Wo * R' ^ (N ^ 2)) ^ ((m ^ 2) ^ 2) * bz ^ (m ^ 2 * (N * m) ^ 2) =
      Wk1 * R ^ ((N * m) ^ 2) * Wkz⁻¹ * (up ^ ((N * m) ^ 2))⁻¹ * Wy ^ ((m ^ 2) ^ 2) := by sorry
