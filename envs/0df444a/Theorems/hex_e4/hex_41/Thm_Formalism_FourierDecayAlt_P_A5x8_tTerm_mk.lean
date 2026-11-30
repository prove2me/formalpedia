-- Prove2me | Theorems.hex_e4.hex_41.Thm_Formalism_FourierDecayAlt_P_A5x8_tTerm_mk
-- name    : Formalism.FourierDecayAlt.P.A5x8.tTerm_mk
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T18:11:34.930828+00:00
-- url     : https://prove2.me/theorems/e4418d8d-2b20-4a11-a2e0-91ed5163a3f8
-- title:
--   A5x8: t Term mk
-- statement:
--   The A5x8 construction uses the t Term mk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/FirstKernelExplicitFormula.lean#L1695-L1704
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/FirstKernelExplicitFormula.lean#L1695-L1704

import Definitions.hex_ab.hex_83.Def_Formalism_HermitianCurvature_BlockKernelPropertiesOfSteps
import Definitions.hex_5f.hex_47.Def_Formalism_DoubleCosetMeasures_LatticeCoset
import Definitions.hex_79.hex_e4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CharacterOrthogonalityDual
import Definitions.hex_b4.hex_3e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_KernelQuotientFinite
import Definitions.hex_27.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FirstKernelPropertiesOfHypotheses
import Definitions.hex_8b.hex_81.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AddedBlockKernelSupport
import Definitions.hex_38.hex_55.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FirstKernelExplicitFormula
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.DoubleCosetMeasures Formalism.FourierDecayAlt.A5
open scoped ComplexConjugate
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.A5x8
variable {K : Type} [CommRing K]
open Classical

theorem Formalism.FourierDecayAlt.P.A5x8.tTerm_mk (R : Subring K) (ψ : AddChar K ℂ) {m m' N N' : ℕ} (hN : N = m + 1)
    (hN' : N' = m' + 1) (Z₁ : Matrix (Fin m) (Fin m) K) (Z₂ : Matrix (Fin m') (Fin m') K) (c : K)
    (x y : Fin m → KR R) (x' y' : Fin m' → KR R) :
    tTerm R ψ hN hN' Z₁ Z₂ c ((x, y), (x', y')) =
      (if IsInt R (bigZ hN Z₁ (outV R x) (outV R y) c) ∧
          IsInt R (bigZ hN' Z₂ (outV R x') (outV R y') c) then
        (Nat.card (isoZZ R (bigZ hN Z₁ (outV R x) (outV R y) c)
          (bigZ hN' Z₂ (outV R x') (outV R y') c)) : ℂ) else 0) *
        ψ (lastE (outV R x) + lastE (outV R y)) *
        conj (ψ (lastE (outV R x') + lastE (outV R y'))) := by sorry
