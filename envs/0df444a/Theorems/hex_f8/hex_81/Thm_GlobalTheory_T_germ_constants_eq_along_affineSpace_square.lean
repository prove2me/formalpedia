-- Prove2me | Theorems.hex_f8.hex_81.Thm_GlobalTheory_T_germ_constants_eq_along_affineSpace_square
-- name    : GlobalTheory.T.germ_constants_eq_along_affineSpace_square
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T22:50:53.046898+00:00
-- url     : https://prove2.me/theorems/f8810ead-5c4c-50ba-8c5b-012c1729c4ef
-- title:
--   T: germ constants eq along affine Space square
-- statement:
--   The T construction uses the germ constants eq along affine Space square property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GermConstantsEqAlongAffineSpaceSquareStatement.lean#L12-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GermConstantsEqAlongAffineSpaceSquareStatement.lean#L12-L13

import Mathlib
import Definitions.hex_2d.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GermConstantsEqAlongAffineSpaceSquare
import Mathlib
import Definitions.hex_a3.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VecOfSpec
import Definitions.hex_19.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GermConstantsEqAlongAffineSpaceSquareStatement
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.EndLoc
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G.Out
open GlobalTheory.HomFixMat GlobalTheory.HomFixUniv
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.germ_constants_eq_along_affineSpace_square : ∀ (Rg : Type) [CommRing Rg] (A₀ T X : Scheme.{0}) (f : A₀ ⟶ Sp Rg) (n : ℕ) (g : T ⟶ Sp (MvPolynomial (Fin n) Rg)) (φ : X ⟶ A₀) (p : X ⟶ T), φ ≫ f = p ≫ g ≫ affπ Rg n → ∀ (z : X) (r : Rg), gs φ z ⊤ (GlobalTheory.FormsLocus.cstT f r) = gs p z ⊤ (GlobalTheory.FormsLocus.ringOf g (MvPolynomial.C r)) := by sorry
