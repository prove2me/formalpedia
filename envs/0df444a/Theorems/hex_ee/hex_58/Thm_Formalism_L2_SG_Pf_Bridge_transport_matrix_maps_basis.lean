-- Prove2me | Theorems.hex_ee.hex_58.Thm_Formalism_L2_SG_Pf_Bridge_transport_matrix_maps_basis
-- name    : Formalism.L2.SG.Pf.Bridge.transport_matrix_maps_basis
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T23:33:57.128838+00:00
-- url     : https://prove2.me/theorems/ee58634b-d3d2-580c-895d-28a67b79e637
-- title:
--   Bridge: transport matrix maps basis
-- statement:
--   The Bridge construction uses the transport matrix maps basis property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/BridgePlace.lean#L431-L435
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/BridgePlace.lean#L431-L435

import Mathlib
import Definitions.hex_61.hex_ba.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierBase
import Definitions.hex_c7.hex_8e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_BridgePlace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory NumberField Formalism.BasicNotions
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Bridge
open Formalism.L2.SG.RealObj Formalism.L2.SG.HidaSetting
open Formalism.L2.SG.RealObj.InfCut
variable {n : ℕ} {ε : Fin n → Bool} {r k : ℕ} {F F' : PtRepPf.Fr ε r k}
  {Qm : Matrix (Fin n) (Fin (2 * r + k + 1)) ℂ} {Qim : Matrix (Fin (2 * r + k + 1)) (Fin n) ℂ} {c : Fin r → ℂ}

theorem Formalism.L2.SG.Pf.Bridge.transport_matrix_maps_basis (hT : TrHyp F Qm Qim c) {m₀ : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ}
    (hm : ∀ i, (Qm * m₀ * Qim) *ᵥ F'.wb i = F.wb i) (i : Fin k) :
    m₀ *ᵥ (Qim *ᵥ F'.wb i) = Qim *ᵥ F.wb i := by sorry
