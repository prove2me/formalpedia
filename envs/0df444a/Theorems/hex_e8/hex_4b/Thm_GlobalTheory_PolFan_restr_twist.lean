-- Prove2me | Theorems.hex_e8.hex_4b.Thm_GlobalTheory_PolFan_restr_twist
-- name    : GlobalTheory.PolFan.restr_twist
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-15T22:51:23.636669+00:00
-- url     : https://prove2.me/theorems/e84b059e-83dd-5ffa-b3d6-7b28b4f9511d
-- title:
--   Pol Fan: restr twist
-- statement:
--   The Pol Fan construction uses the restr twist property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsEqAddOfRedVEq.lean#L206-L210
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsEqAddOfRedVEq.lean#L206-L210

import Mathlib
import Definitions.hex_6c.hex_24.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_SumMulEqZeroOfSumToReal
import Definitions.hex_de.hex_82.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SysExOfPol
import Definitions.hex_c0.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsEqAddOfRedVEq
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.TorRef
open GlobalTheory GlobalTheory.PolFan
variable (O : Type) [CommRing O] [Module.Finite ℤ O]
variable {O}

theorem GlobalTheory.PolFan.restr_twist (φ : InvFun ℤ) (σ : O ≃+* O) (n : ℕ) (B : (Fin n → O) → (Fin n → O) → ℝ) :
    (restr O φ).toFun n (fun a b => B (fun i => σ (a i)) (fun i => σ (b i))) = (restr O φ).toFun n B := by sorry
