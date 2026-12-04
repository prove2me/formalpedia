-- Prove2me | Theorems.hex_e8.hex_14.Thm_Formalism_L2_SG_Pf_Bridge_bridge_place
-- name    : Formalism.L2.SG.Pf.Bridge.bridge_place
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T23:33:45.37132+00:00
-- url     : https://prove2.me/theorems/e8140a24-a055-58e7-8e1b-c6f2513348fd
-- title:
--   Bridge: bridge place
-- statement:
--   The Bridge construction uses the bridge place property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/BridgePlace.lean#L449-L617
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/BridgePlace.lean#L449-L617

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

theorem Formalism.L2.SG.Pf.Bridge.bridge_place (hT : TrHyp F Qm Qim c) (hT' : TrHyp F' Qm Qim c) {sc : ℝ} (hsc : sc ≠ 0)
    {g gi H Hi H' H'i : Matrix (Fin n) (Fin n) ℂ} (hgi : g * gi = 1)
    (hH : Hᴴ * Formalism.REAL.Jm ε * H = Formalism.REAL.Jm ε) (hHi : H * Hi = 1) (hiH : Hi * H = 1)
    (hHe : ∀ a, H *ᵥ F.e a = F.e a) (hHf : ∀ a, H *ᵥ F.fd a = F.fd a) (hHz : H *ᵥ F.z = F.z)
    (hH' : H'ᴴ * Formalism.REAL.Jm ε * H' = Formalism.REAL.Jm ε) (hH'i : H' * H'i = 1) (hiH' : H'i * H' = 1)
    (hH'e : ∀ a, H' *ᵥ F'.e a = F'.e a) (hH'f : ∀ a, H' *ᵥ F'.fd a = F'.fd a) (hH'z : H' *ᵥ F'.z = F'.z)
    {i0 : Fin k}
    (hD : Formalism.L2.SG.RealObj.IsDFrame ε (famSc sc F.e F.z) (famSc sc F'.e F'.z) g gi F.wb F'.wb i0 i0
      (mW F H) (mW F' H'))
    {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq]
    (Bs : Formalism.FourierDecayAlt.B.RealPlaceData k r Wp Wq) (hz : Bs.z = Qim *ᵥ F.z) (hz' : Bs.z' = Qim *ᵥ F'.z)
    (m₀ : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ) (hm : ∀ i, (Qm * m₀ * Qim) *ᵥ F'.wb i = F.wb i) :
    Formalism.FourierDecayAlt.D.IsDFrame Bs (Qim *ᵥ F'.wb i0) m₀ (Qim * (Hi * g * H') * Qm) := by sorry
