-- Prove2me | Theorems.hex_e5.hex_90.Thm_GlobalTheory_ChernReg_MatCompat_eq_zero_of_diag
-- name    : GlobalTheory.ChernReg.MatCompat.eq_zero_of_diag
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T01:20:53.399353+00:00
-- url     : https://prove2.me/theorems/e5904a98-4a8e-5c44-b9ec-38e0cd2dd318
-- title:
--   Mat Compat: eq zero of diag
-- statement:
--   The Mat Compat construction uses the eq zero of diag property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ChartMatrixChangeOfCoordinates.lean#L53-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ChartMatrixChangeOfCoordinates.lean#L53-L65

import Mathlib
import Definitions.hex_14.hex_b2.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MemSupportBDIff
import Definitions.hex_ed.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsExphOnEmpty
import Definitions.hex_82.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChartMatrixChangeOfCoordinates
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Limits NumberField IsDedekindDomain Filter Topology Matrix
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.Geo
open GlobalTheory GlobalTheory.Toroidal GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.CxPts GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4O GlobalTheory.ChernReg
open scoped TensorProduct ContDiff
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ChernReg GlobalTheory.ChernReg.MatCompat
open Complex
variable {d : ℕ}

theorem GlobalTheory.ChernReg.MatCompat.eq_zero_of_diag {E : Type} [AddCommGroup E] [Module ℂ E] (f : E → E → ℂ)
    (hadd : ∀ x y z, f (x + y) z = f x z + f y z) (hsmul : ∀ (c : ℂ) x z, f (c • x) z = c * f x z)
    (hadd' : ∀ x y z, f x (y + z) = f x y + f x z) (hsmul' : ∀ (c : ℂ) x z, f x (c • z) = starRingEnd ℂ c * f x z)
    (h0 : ∀ x, f x x = 0) (ξ ζ : E) : f ξ ζ = 0 := by sorry
