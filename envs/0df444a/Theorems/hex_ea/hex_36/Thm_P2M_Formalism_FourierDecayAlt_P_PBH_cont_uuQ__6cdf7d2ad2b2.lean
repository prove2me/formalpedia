-- Prove2me | Theorems.hex_ea.hex_36.Thm_P2M_Formalism_FourierDecayAlt_P_PBH_cont_uuQ__6cdf7d2ad2b2
-- name    : P2M_Formalism_FourierDecayAlt_P_PBH_cont_uuQ__6cdf7d2ad2b2
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T22:13:24.302042+00:00
-- url     : https://prove2.me/theorems/ea36a76d-a2d6-5aa9-92b4-feed5d1597d9
-- title:
--   P2 M Formalism Fourier Decay Alt P PBH cont uu Q  6cdf7d2ad2b2: P2 M Formalism Fourier Decay Alt P PBH cont uu Q  6cdf7d2ad2b2
-- statement:
--   The P2 M Formalism Fourier Decay Alt P PBH cont uu Q  6cdf7d2ad2b2 construction uses the P2 M Formalism Fourier Decay Alt P PBH cont uu Q  6cdf7d2ad2b2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/OuterProductMatrix.lean#L190-L194
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/OuterProductMatrix.lean#L190-L194

import Definitions.hex_fd.hex_54.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LinearFormRadicalRankOne
import Definitions.hex_54.hex_c4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OuterProductMatrix
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open scoped ComplexConjugate
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.style.haveILetI false
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBH
open Dx2.Split Dx2.SplitM
variable {k j ρ : ℕ}

theorem P2M_Formalism_FourierDecayAlt_P_PBH_cont_uuQ__6cdf7d2ad2b2 (cy' : Fin (2 * ρ + k + 1) → ℂ) :
    Continuous (fun cm' : Fin (2 * ρ + k + 1) → Fin j → ℂ => uuQ' (k := k) (ρ := ρ) cy' cm') := by sorry

alias «Formalism».«FourierDecayAlt».«P».«PBH».«cont_uuQ'» := P2M_Formalism_FourierDecayAlt_P_PBH_cont_uuQ__6cdf7d2ad2b2
