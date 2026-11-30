-- Prove2me | Theorems.hex_fa.hex_62.Thm_Formalism_GM_gammaIntegralityLemmas_fock_smul_right
-- name    : Formalism.GM.gammaIntegralityLemmas.fock_smul_right
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-22T22:23:51.025262+00:00
-- url     : https://prove2.me/theorems/fa62bfe1-7e5a-4c34-ba6d-0e7566f4c8ef
-- title:
--   gamma Integrality Lemmas: fock smul right
-- statement:
--   The gamma Integrality Lemmas construction uses the fock smul right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/MahlerMeasure/MahlerMeasureProofs/GamInt.lean#L342-L344
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/MahlerMeasure/MahlerMeasureProofs/GamInt.lean#L342-L344

import Definitions.hex_03.hex_f9.Def_Formalism_MahlerMeasure_GamInt
import Mathlib
import Definitions.hex_93.hex_dc.Def_Formalism_MahlerMeasure_MahlerMeasureProofs_GamInt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.GM Formalism.GM.gammaIntegralityLemmas
open MvPolynomial Finset
variable {p : ℕ} [hp : Fact p.Prime]
variable {σ : Type} [Fintype σ] [DecidableEq σ]

theorem Formalism.GM.gammaIntegralityLemmas.fock_smul_right (c : ℚ_[p]) (F G : MvPolynomial σ ℚ_[p]) :
    Formalism.GM.M.fock p F (c • G) = c * Formalism.GM.M.fock p F G := by sorry
