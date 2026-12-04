-- Prove2me | Theorems.hex_dd.hex_25.Thm_Formalism_L2_SG_Pf_AllRowsWt_wt_indep
-- name    : Formalism.L2.SG.Pf.AllRowsWt.wt_indep
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T00:05:52.17404+00:00
-- url     : https://prove2.me/theorems/dd25e9a5-adf2-50a1-9da5-5c1d44e14ffa
-- title:
--   All Rows Wt: wt indep
-- statement:
--   The All Rows Wt construction uses the wt indep property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/AllRowsWt.lean#L264-L273
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/AllRowsWt.lean#L264-L273

import Mathlib
import Definitions.hex_c5.hex_32.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AllRowsTr
import Definitions.hex_bc.hex_9e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_AllRowsOf
import Definitions.hex_e9.hex_07.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AllRowsWt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MonoidAlgebra Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.AllRowsWt
open Formalism.MainNotions.ArithmeticCylinders Formalism.L2.SG.Pf.AllRowsGA Formalism.L2.SG.Pf.AllRowsTr
variable {g : ℕ} [Fact g.Prime] {N kk s : ℕ}

theorem Formalism.L2.SG.Pf.AllRowsWt.wt_indep (ψ ψ' : AddChar (ZMod g) ℂ) (h : ψ ≠ 1) (h' : ψ' ≠ 1) (e : MonoidAlgebra ℂ (GL (Fin N) (ZMod g)))
    (hc : ∀ y, e * y = y * e) :
    (eJ g N kk s ψ' * e).coeff 1 = (eJ g N kk s ψ * e).coeff 1 ∧ (eJ g N kk s ψ').coeff 1 = (eJ g N kk s ψ).coeff 1 := by sorry
