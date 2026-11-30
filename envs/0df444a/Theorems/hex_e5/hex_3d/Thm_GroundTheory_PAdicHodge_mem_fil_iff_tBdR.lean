-- Prove2me | Theorems.hex_e5.hex_3d.Thm_GroundTheory_PAdicHodge_mem_fil_iff_tBdR
-- name    : GroundTheory.PAdicHodge.mem_fil_iff_tBdR
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T03:49:42.088523+00:00
-- url     : https://prove2.me/theorems/e53d7eed-5660-5d61-9a70-b5fc61ae3f0d
-- title:
--   PAdic Hodge: mem fil iff t Bd R
-- statement:
--   The PAdic Hodge construction uses the mem fil iff t Bd R property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ThetaBDeRhamPlusFieldCycloUnitBdRZpow.lean#L31-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ThetaBDeRhamPlusFieldCycloUnitBdRZpow.lean#L31-L34

import Mathlib
import Definitions.hex_03.hex_eb.Def_GroundTheory_PAdicHodge_UntiltFrobeniusEquivSymmEpsilonNeOne
import Definitions.hex_e3.hex_18.Def_GroundTheory_PAdicHodge_BdRTGalois
import Definitions.hex_9c.hex_11.Def_GroundTheory_PAdicHodge_BdRField
import Definitions.hex_25.hex_28.Def_GroundTheory_PAdicHodge_BdRAlgCl
import Definitions.hex_d0.hex_98.Def_GroundTheory_PAdicHodge_ThetaBDeRhamPlusFieldCycloUnitBdRZpow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open Ideal IsLocalRing
open GroundTheory GroundTheory.PAdicHodge
variable {p : ℕ} [Fact p.Prime]
local notation "𝔹" => BDeRhamPlus (normInteger ℂ_[p]) p
local notation "𝔹dR" => BDeRham (normInteger ℂ_[p]) p

theorem GroundTheory.PAdicHodge.mem_fil_iff_tBdR {i : ℤ} {x : 𝔹dR} :
    x ∈ IsPerfectoidField.fil ℂ_[p] p i ↔
      ∃ b : 𝔹, x = algebraMap 𝔹 𝔹dR (tBdR p) ^ i * algebraMap 𝔹 𝔹dR b := by sorry
