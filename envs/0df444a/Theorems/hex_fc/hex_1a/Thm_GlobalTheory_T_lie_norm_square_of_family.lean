-- Prove2me | Theorems.hex_fc.hex_1a.Thm_GlobalTheory_T_lie_norm_square_of_family
-- name    : GlobalTheory.T.lie_norm_square_of_family
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T12:28:42.336377+00:00
-- url     : https://prove2.me/theorems/fc1a4a86-c328-5ce5-a9ff-d51544ee3c7b
-- title:
--   T: lie norm square of family
-- statement:
--   The T construction uses the lie norm square of family property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/LieNormSquareOfFamilyStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/LieNormSquareOfFamilyStatement.lean#L9-L10

import Mathlib
import Definitions.hex_59.hex_f8.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieNormSquareOfFamily
import Definitions.hex_d7.hex_ec.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsCMFrame
import Definitions.hex_8d.hex_14.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieNormSquareOfFamilyStatement
import Theorems.hex_49.hex_a5.Thm_GlobalTheory_CompanionTheory_Relay_lie_norm_square_of_family
import Theorems.hex_3c.hex_29.Thm_PositivityTheory_Xgf_lie_norm_square_of_family

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Matrix GlobalTheory GlobalTheory.CM GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl
open scoped ComplexOrder
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.lie_norm_square_of_family : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (R : Type) [CommRing R] (ω : R) (C : Ell H R ω) (T : PAT H (Sp R)) (h : D.La → D.La → OK H) (L : Submodule (𝓞 E) D.La) (ψ : L → (C.P.A ⟶ T.t.G)) (σ : R →+* ℂ) (κ : OK H →+* ℂ) (r : ℝ) (n : ℕ) (a : Fin n → L) (u : Fin n → (epsAt (spMap σ) ⟶ T.t.G)), IsFam C T h L ψ → κ (wK H) = σ ω → IsLieNormSq C.P C.v σ r → (∀ k, (u k).left = spMap (dualMap σ) ≫ C.v.left ≫ (ψ (a k)).left) → IsHodgeGram T.t.G T.t.PP.L (spMap σ) u (Matrix.of fun k k' => r * κ (h (a k) (a k'))) := by sorry
