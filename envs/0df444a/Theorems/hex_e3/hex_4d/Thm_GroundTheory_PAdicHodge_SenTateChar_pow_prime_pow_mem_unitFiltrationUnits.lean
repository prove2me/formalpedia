-- Prove2me | Theorems.hex_e3.hex_4d.Thm_GroundTheory_PAdicHodge_SenTateChar_pow_prime_pow_mem_unitFiltrationUnits
-- name    : GroundTheory.PAdicHodge.SenTateChar.pow_prime_pow_mem_unitFiltrationUnits
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T12:38:52.800437+00:00
-- url     : https://prove2.me/theorems/e34db038-13ac-576a-9f82-08efb06d874c
-- title:
--   Sen Tate Char: pow prime pow mem unit Filtration Units
-- statement:
--   The Sen Tate Char construction uses the pow prime pow mem unit Filtration Units property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/SenTateCharUnitPow.lean#L122-L129
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/SenTateCharUnitPow.lean#L122-L129

import Mathlib
import Definitions.hex_0b.hex_99.Def_GroundTheory_LocalFields_PadicExp
import Definitions.hex_82.hex_f9.Def_GroundTheory_LocalFields_UnitsPowers
import Definitions.hex_71.hex_39.Def_GroundTheory_LocalFields_PrincipalUnitsModule
import Definitions.hex_b1.hex_e4.Def_GroundTheory_PAdicHodge_FieldOfNormsRam
import Definitions.hex_8c.hex_41.Def_GroundTheory_LocalFields_Examples
import Definitions.hex_03.hex_75.Def_GroundTheory_PAdicHodge_SenTateCharUnitPow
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
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.SenTateChar
open GroundTheory.LocalField ValuativeRel IsLocalRing
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
variable (p : ℕ) [hp : Fact p.Prime] [CharP 𝓀[K] p]

theorem GroundTheory.PAdicHodge.SenTateChar.pow_prime_pow_mem_unitFiltrationUnits {x : Kˣ} (hx : x ∈ unitFiltrationUnits K 1) (n : ℕ) :
    x ^ p ^ n ∈ unitFiltrationUnits K (n + 1) := by sorry
