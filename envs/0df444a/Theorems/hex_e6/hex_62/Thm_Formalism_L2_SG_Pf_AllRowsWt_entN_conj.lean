-- Prove2me | Theorems.hex_e6.hex_62.Thm_Formalism_L2_SG_Pf_AllRowsWt_entN_conj
-- name    : Formalism.L2.SG.Pf.AllRowsWt.entN_conj
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T00:12:37.7538+00:00
-- url     : https://prove2.me/theorems/e662b0a9-00b2-5897-8775-f1f5272d4fd0
-- title:
--   All Rows Wt: ent N conj
-- statement:
--   The All Rows Wt construction uses the ent N conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/AllRowsWt.lean#L25-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/AllRowsWt.lean#L25-L32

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
variable {g : ℕ} [Fact g.Prime] {N : ℕ} (kk s : ℕ) (c : ZMod g)

theorem Formalism.L2.SG.Pf.AllRowsWt.entN_conj (u : Matrix (Fin N) (Fin N) (ZMod g)) (a b : ℕ) :
    entN (diagonal (fun i : Fin N => (tN kk s c i)⁻¹) * u * diagonal (fun i : Fin N => tN kk s c i)) a b =
      (tN kk s c a)⁻¹ * tN kk s c b * entN u a b := by sorry
