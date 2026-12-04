-- Prove2me | Theorems.hex_f4.hex_af.Thm_Formalism_FourierDecayAlt_P_PBL_cW_plusW
-- name    : Formalism.FourierDecayAlt.P.PBL.cW_plusW
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T21:53:10.662634+00:00
-- url     : https://prove2.me/theorems/f4af3e51-eb15-551b-a2df-61911a72df90
-- title:
--   PBL: c W plus W
-- statement:
--   The PBL construction uses the c W plus W property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CWConsPlus.lean#L47-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CWConsPlus.lean#L47-L56

import Definitions.hex_7d.hex_78.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TopRatio
import Definitions.hex_f4.hex_a7.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InsertUnitMatrixZeroApply
import Definitions.hex_59.hex_e5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CWConsPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBL
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Wd
open scoped ComplexConjugate
noncomputable section
variable {n : ℕ}

theorem Formalism.FourierDecayAlt.P.PBL.cW_plusW (P : M.Par) (l0 : ℕ) (a : List C.Letter) (e : Ix (Fin a.length)) (ρ : M.Ty P) :
    ∀ ys : List ℝ, Top.cW P l0 (KB.plusW ys a) (KB.firstSt ys e) ρ = Top.cW P l0 a e ρ * topRprod l0 a e ρ ys
  := by sorry
