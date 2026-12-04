-- Prove2me | Theorems.hex_e1.hex_f0.Thm_Formalism_FourierDecayAlt_P_PBG_cpt_sum
-- name    : Formalism.FourierDecayAlt.P.PBG.cpt_sum
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T21:53:35.524362+00:00
-- url     : https://prove2.me/theorems/e1f0c284-a407-5ecd-a7ab-144475f85bed
-- title:
--   PBG: cpt sum
-- statement:
--   The PBG construction uses the cpt sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/PBGSlice.lean#L37-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/PBGSlice.lean#L37-L44

import Definitions.hex_f2.hex_10.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBGDegW
import Definitions.hex_11.hex_93.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBGInt
import Definitions.hex_47.hex_62.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SliceCompactSupportCoefficient
import Definitions.hex_80.hex_77.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBGSlice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset
open scoped ComplexConjugate
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBG
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants
variable {k ρ : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq]

theorem Formalism.FourierDecayAlt.P.PBG.cpt_sum (Bs : B.RealPlaceData k ρ Wp Wq) {ι : Type} (S : Finset ι) (c : ι → ℂ) (F : ι → B.Mat k ρ → (Wq →L[ℂ] Wp))
    (hF : ∀ i, KB.CptCoef Bs (F i)) : KB.CptCoef Bs (∑ i ∈ S, c i • F i) := by sorry
