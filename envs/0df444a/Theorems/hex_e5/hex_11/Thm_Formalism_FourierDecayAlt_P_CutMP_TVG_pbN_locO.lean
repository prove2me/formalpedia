-- Prove2me | Theorems.hex_e5.hex_11.Thm_Formalism_FourierDecayAlt_P_CutMP_TVG_pbN_locO
-- name    : Formalism.FourierDecayAlt.P.CutMP.TVG.pbN_locO
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T01:24:06.256738+00:00
-- url     : https://prove2.me/theorems/e511d670-1da7-594a-9925-bde4178f0021
-- title:
--   TVG: pb N loc O
-- statement:
--   The TVG construction uses the pb N loc O property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJDHatJDACapTodaVGrp.lean#L23-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJDHatJDACapTodaVGrp.lean#L23-L28

import Definitions.hex_ee.hex_85.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDACapTodaVGrpCut
import Definitions.hex_de.hex_59.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDACapTodaVGrp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.TVG
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.P.Qx5 Formalism.FourierDecayAlt.P.Qx2 Formalism.FourierDecayAlt.P.PBN Formalism.FourierDecayAlt.P.PBN.MC
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {r : ℕ} {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]

theorem Formalism.FourierDecayAlt.P.CutMP.TVG.pbN_locO (i : ℕ) {f₁ f₂ : (Fin r → ℂ) → X} (h : ∀ c ∈ OmX r, f₁ c = f₂ c) {c : Fin r → ℂ}
    (hc : c ∈ OmX r) : pbN r i f₁ c = pbN r i f₂ c := by sorry
