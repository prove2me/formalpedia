-- Prove2me | Theorems.hex_e4.hex_38.Thm_Formalism_CountingSumsFrames_TO_piPsi_mem
-- name    : Formalism.CountingSumsFrames.TO.piPsi_mem
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T22:33:10.990442+00:00
-- url     : https://prove2.me/theorems/e438ee37-dddf-4417-a1d7-ca6f3f108c43
-- title:
--   TO: pi Psi mem
-- statement:
--   The TO construction uses the pi Psi mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PolynomialDimension/MultinomialDepth/TieOps.lean#L2558-L2559
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PolynomialDimension/MultinomialDepth/TieOps.lean#L2558-L2559

import Definitions.hex_a1.hex_79.Def_Formalism_PolynomialDimension_MultinomialDepth_PartnerM
import Definitions.hex_2a.hex_c1.Def_Formalism_MahlerMeasure_MahlerMeasureProofs_WeightSpaceDimensionMonotone
import Definitions.hex_93.hex_dc.Def_Formalism_MahlerMeasure_MahlerMeasureProofs_GamInt
import Definitions.hex_5d.hex_49.Def_Formalism_MahlerMeasure_MahlerMeasureProofs_LieMat
import Definitions.hex_c9.hex_c7.Def_Formalism_PolynomialDimension_MultinomialDepth_TieOps
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.CountingSumsFrames Formalism.CountingSumsFrames.TO
open Formalism.GM Formalism.GM.M Formalism.GM.DimensionMonotonicity MvPolynomial Finset
variable {p : ℕ} [Fact p.Prime] {N r : ℕ}
variable [NeZero r] (L : Letters N) (j0 e : ℕ) {q : ℕ} (J : Fin q → ℕ) (M : Fin q → WithTop ℤ)
  (Pi φ : MvPolynomial (Fin N × Fin r) ℚ_[p] →ₗ[ℚ_[p]] MvPolynomial (Fin N × Fin r) ℚ_[p])
  (hPi : IsProjC L j0 e J M Pi) (hφ : IsEqC L j0 J M φ)
include hPi

theorem Formalism.CountingSumsFrames.TO.piPsi_mem (x : MvPolynomial (Fin N × Fin r) ℚ_[p]) : Pi (psi p L j0 x) ∈ Cset p L j0 J M := by sorry
