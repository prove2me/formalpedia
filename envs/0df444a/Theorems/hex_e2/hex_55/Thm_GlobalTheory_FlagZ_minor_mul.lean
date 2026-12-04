-- Prove2me | Theorems.hex_e2.hex_55.Thm_GlobalTheory_FlagZ_minor_mul
-- name    : GlobalTheory.FlagZ.minor_mul
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T09:25:35.002765+00:00
-- url     : https://prove2.me/theorems/e2555911-3d64-5d9f-8d4a-b42354abbb47
-- title:
--   Flag Z: minor mul
-- statement:
--   The Flag Z construction uses the minor mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/NormSqColGrLineOfOrthogonal.lean#L55-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/NormSqColGrLineOfOrthogonal.lean#L55-L64

import Mathlib
import Definitions.hex_e8.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NefFibOfIsNef
import Definitions.hex_f5.hex_d9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GenericPointAsIdeal
import Definitions.hex_ca.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CurveCl
import Definitions.hex_5a.hex_55.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_FlatImageOfOverFractionFieldOfValuationRing
import Definitions.hex_23.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverCompOfIsClosedImmersion
import Definitions.hex_7c.hex_61.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_MulConjTransposeEqOneOfOrthonormal
import Definitions.hex_24.hex_9e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NormSqColGrLineOfOrthogonal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory.ProjSpace GlobalTheory.CxPts GlobalTheory.Points GlobalTheory.CechPic
open GlobalTheory GlobalTheory.FlagZ
variable {N : ℕ} {A B : Type} [CommRing A] [CommRing B]

theorem GlobalTheory.FlagZ.minor_mul (g b : Matrix (Fin N) (Fin N) A) (l : Fin (N + 1))
    (hb : ∀ i j : Fin N, (j : ℕ) < l → (l : ℕ) ≤ i → b i j = 0) (I : Rows N l) :
    minor (g * b) l I = minor g l I * (b.submatrix (Fin.castLE l.is_le) (Fin.castLE l.is_le)).det := by sorry
