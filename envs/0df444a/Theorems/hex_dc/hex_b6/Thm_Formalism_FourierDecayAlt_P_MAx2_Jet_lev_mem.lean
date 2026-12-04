-- Prove2me | Theorems.hex_dc.hex_b6.Thm_Formalism_FourierDecayAlt_P_MAx2_Jet_lev_mem
-- name    : Formalism.FourierDecayAlt.P.MAx2.Jet.lev_mem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T10:39:54.293308+00:00
-- url     : https://prove2.me/theorems/dcb63f6c-4bd4-5760-bae9-cb0ae87a6f9a
-- title:
--   Jet: lev mem
-- statement:
--   The Jet construction uses the lev mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/SquareIntegrableGammaZetabarInv.lean#L1417-L1440
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/SquareIntegrableGammaZetabarInv.lean#L1417-L1440

import Definitions.hex_89.hex_10.Def_Formalism_HermitianCurvature_StatementMA
import Definitions.hex_51.hex_2b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CoordinateCommuteRaisingConstant
import Definitions.hex_45.hex_85.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_WordStatementsAllHold
import Definitions.hex_b1.hex_97.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AdmissibleRecOfAdmissibleWord
import Definitions.hex_49.hex_c9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InterlaceSignTwo
import Definitions.hex_f4.hex_00.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_Interlace
import Definitions.hex_2b.hex_68.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DerivedCoefficientIntegrable
import Definitions.hex_ed.hex_c4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SquareIntegrableGammaZetabarInv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.MAx2 Formalism.FourierDecayAlt.P.MAx2.Jet
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr
noncomputable section
variable (P : M.Par)
variable {L : LevelData (A P (DQ P)) P.r} (hL : IsModelLevel P (DQ P) L)
include hL

theorem Formalism.FourierDecayAlt.P.MAx2.Jet.lev_mem : (∀ l, L.p l ∈ TS P) ∧ (∀ l, L.pb l ∈ TS P) ∧ (∀ l, L.c l ∈ TS P) ∧ (∀ l, L.ci l ∈ TS P) ∧
    (∀ l, L.cb l ∈ TS P) ∧ (∀ l, L.cbi l ∈ TS P) ∧ L.ζ ∈ TS P ∧ L.ζi ∈ TS P ∧ L.ζb ∈ TS P ∧ L.ζbi ∈ TS P ∧
    L.GG ∈ TS P ∧ L.GGi ∈ TS P ∧ L.nab ∈ TS P ∧ L.nabs ∈ TS P := by sorry
