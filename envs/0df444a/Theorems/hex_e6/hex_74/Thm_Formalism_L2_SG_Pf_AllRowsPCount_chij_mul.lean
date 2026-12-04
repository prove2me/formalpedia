-- Prove2me | Theorems.hex_e6.hex_74.Thm_Formalism_L2_SG_Pf_AllRowsPCount_chij_mul
-- name    : Formalism.L2.SG.Pf.AllRowsPCount.chij_mul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T18:54:41.230524+00:00
-- url     : https://prove2.me/theorems/e6742b25-a4c4-5e05-891b-660c43cc2088
-- title:
--   All Rows PCount: chij mul
-- statement:
--   The All Rows PCount construction uses the chij mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/AllRowsPCount.lean#L384-L392
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/AllRowsPCount.lean#L384-L392

import Mathlib
import Definitions.hex_ce.hex_f9.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AllRowsLab
import Definitions.hex_c9.hex_96.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AllRowsPCount
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MonoidAlgebra
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.AllRowsPCount
open Formalism.L2.SG.Pf.AllRowsGA Formalism.L2.SG.Pf.AllRowsTr
open Classical
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.ArithmeticCylinders Formalism.L2.SG.AllRowsOf Formalism.L2.SG.Pf.AllRowsTr Formalism.L2.SG.Pf.AllRowsWt
  Formalism.L2.SG.Pf.AllRowsEtOne Formalism.L2.SG.Pf.AllRowsKpp Formalism.L2.SG.Pf.AllRowsGA
variable {D : D7} (P : G0g D.nd) (ψ : ∀ kv : (Σ k : Fin 2, D.nd.PlG k), AddChar (ZMod (D.host.g kv.1)) ℂ)
  (p : (Σ k : Fin 2, D.nd.PlG k) → Prop)

theorem Formalism.L2.SG.Pf.AllRowsPCount.chij_mul (a b : G0g D.nd) (ha : ∀ kv, p kv → PJ D.R.k (D.R.m / 2 - 1) (cj P a kv))
    (hb : ∀ kv, p kv → PJ D.R.k (D.R.m / 2 - 1) (cj P b kv)) :
    chij P ψ p (a * b) = chij P ψ p a * chij P ψ p b := by sorry
