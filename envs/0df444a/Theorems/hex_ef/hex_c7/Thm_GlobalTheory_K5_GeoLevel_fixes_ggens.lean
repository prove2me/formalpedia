-- Prove2me | Theorems.hex_ef.hex_c7.Thm_GlobalTheory_K5_GeoLevel_fixes_ggens
-- name    : GlobalTheory.K5.GeoLevel.fixes_ggens
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T18:14:09.260309+00:00
-- url     : https://prove2.me/theorems/efc724c5-caf1-50d2-8dc1-17120c751f81
-- title:
--   Geo Level: fixes ggens
-- statement:
--   The Geo Level construction uses the fixes ggens property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsFiniteLevelApproxOfGeometricInvariantModPo.lean#L24-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsFiniteLevelApproxOfGeometricInvariantModPo.lean#L24-L33

import Mathlib
import Definitions.hex_1c.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IntegralLocallyConstCochainModPow
import Definitions.hex_17.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SmallTracesSubgroupGaloisTowerTopStatement
import Definitions.hex_8c.hex_82.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_InvariantsFromFiniteLevel
import Definitions.hex_8c.hex_89.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsFiniteLevelApproxOfGeometricInvariantModPo
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.K5
open GlobalTheory GlobalTheory.K5 GlobalTheory.K5.GeoLevel
variable {p : ℕ} [Fact p.Prime] {Ω : Type} [Field Ω] [Algebra (O0 p) Ω]

theorem GlobalTheory.K5.GeoLevel.fixes_ggens (T : Tower p Ω) (N : ℕ) (g : Gal p Ω)
    (hg : g ∈ Ggeo p Ω ⊓ MulAction.stabilizer (Gal p Ω) (T.qq N)) :
    ∀ a ∈ ggens T N, g a = a := by sorry
