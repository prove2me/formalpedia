-- Prove2me | Theorems.hex_fd.hex_a5.Thm_Formalism_FourierDecayAlt_P_CutBP_sum_abs_cs
-- name    : Formalism.FourierDecayAlt.P.CutBP.sum_abs_cs
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T15:21:25.828049+00:00
-- url     : https://prove2.me/theorems/fda5bcc6-688c-5d06-b54c-3fc7ff667499
-- title:
--   Cut BP: sum abs cs
-- statement:
--   The Cut BP construction uses the sum abs cs property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutNFId.lean#L76-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutNFId.lean#L76-L80

import Definitions.hex_3f.hex_22.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutLimENF
import Definitions.hex_67.hex_aa.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_cut_PtwCut
import Definitions.hex_9e.hex_fa.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNFId
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutBP
open Formalism.FourierDecayAlt Formalism.QuantumDeterminants Filter Topology MeasureTheory
noncomputable section
open Classical
variable {P : M.Par} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq]

theorem Formalism.FourierDecayAlt.P.CutBP.sum_abs_cs {ι : Type} (s : Finset ι) (a b c : ι → ℝ) (h : ∀ i ∈ s, |a i| ≤ (b i + c i) / 2) :
    |∑ i ∈ s, a i| ≤ (∑ i ∈ s, b i + ∑ i ∈ s, c i) / 2 := by sorry
