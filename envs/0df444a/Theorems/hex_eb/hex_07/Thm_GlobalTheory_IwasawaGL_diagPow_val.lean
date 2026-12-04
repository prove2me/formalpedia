-- Prove2me | Theorems.hex_eb.hex_07.Thm_GlobalTheory_IwasawaGL_diagPow_val
-- name    : GlobalTheory.IwasawaGL.diagPow_val
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T02:57:28.26773+00:00
-- url     : https://prove2.me/theorems/eb0764b9-0cd4-5394-9a59-e3a303dfc4e4
-- title:
--   Iwasawa GL: diag Pow val
-- statement:
--   The Iwasawa GL construction uses the diag Pow val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IwasawaDecompositionAdicCompletionGLDiagonalPowe.lean#L14-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IwasawaDecompositionAdicCompletionGLDiagonalPowe.lean#L14-L16

import Mathlib
import Definitions.hex_b7.hex_b2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsRapidInf
import Definitions.hex_ca.hex_df.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__StrongMultiplicityOne_59bf7b91776426f4
import Definitions.hex_65.hex_e6.Def_GroundTheory_AutomorphicForms_MultiplicityOne_Injective
import Definitions.hex_62.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WhitMulLocGLDiagPowOfFixed
import Definitions.hex_42.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFixedOfMemISup
import Definitions.hex_db.hex_c2.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Spherical
import Definitions.hex_c7.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IwasawaDecompositionAdicCompletionGLDiagonalPowe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.CuspRep Formalism.UG GlobalTheory.LFun Matrix
noncomputable section
open GlobalTheory GlobalTheory.IwasawaGL

theorem GlobalTheory.IwasawaGL.diagPow_val {K : Type} [Field K] {n : ℕ} (ϖ : Kˣ) (l : Fin n → ℕ) :
    ((GlobalTheory.JSW.diagPow ϖ l : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) =
      Matrix.diagonal (fun i => ((ϖ ^ l i : Kˣ) : K)) := by sorry
