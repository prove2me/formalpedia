-- Prove2me | Theorems.hex_eb.hex_69.Thm_PositivityTheory_Xgn_A_powspan_span_stable
-- name    : PositivityTheory.Xgn.A_powspan.span_stable
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T08:56:38.255203+00:00
-- url     : https://prove2.me/theorems/eb694762-dc48-52a6-99a1-e67413c93a6a
-- title:
--   A powspan: span stable
-- statement:
--   The A powspan construction uses the span stable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/XPowspan.lean#L13-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/XPowspan.lean#L13-L22

import Mathlib
import Definitions.hex_4b.hex_5f.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LieLatticeData
import Definitions.hex_6c.hex_64.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_XPowspan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.CompanionTheory.Ar.Num
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.A_powspan
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω]

theorem PositivityTheory.Xgn.A_powspan.span_stable (R : Subalgebra o Ω) (S : Set Ω) {a : Ω} (ha : a ∈ R) {v : Ω}
    (hv : v ∈ spanOver R S) : a * v ∈ spanOver R S := by sorry
