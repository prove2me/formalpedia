-- Prove2me | Theorems.hex_f9.hex_d1.Thm_GlobalTheory_CompanionTheory_RealHCLv_XW_mk
-- name    : GlobalTheory.CompanionTheory.RealHCLv.XW_mk
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T20:49:17.948343+00:00
-- url     : https://prove2.me/theorems/f9d1249f-ab59-52e9-882b-db4ccfcec262
-- title:
--   Real HCLv: XW mk
-- statement:
--   The Real HCLv construction uses the XW mk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HarishChandraDecompositionLevi.lean#L167-L169
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HarishChandraDecompositionLevi.lean#L167-L169

import Mathlib
import Definitions.hex_b9.hex_7e.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RealLeviDescent_InjectiveDecompositionAction
import Definitions.hex_c7.hex_e7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EvaluationGenerator
import Definitions.hex_a2.hex_25.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsAdFamL
import Definitions.hex_cb.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HarishChandraDecompositionLevi
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RealHCLv
open PositivityTheory.RgBcC.RealD
open Formalism.REAL (GlRel)
variable {n : ℕ}
variable (lev : Fin n → ℕ)

theorem GlobalTheory.CompanionTheory.RealHCLv.XW_mk (s : Bool) {p q : Fin n} (h : lev p = lev q) (t : UE n) :
    XW lev s p q (Submodule.Quotient.mk t) = Submodule.Quotient.mk (EU s p q t) := by sorry
