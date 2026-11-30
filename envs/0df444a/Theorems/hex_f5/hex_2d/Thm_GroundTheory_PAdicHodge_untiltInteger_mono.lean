-- Prove2me | Theorems.hex_f5.hex_2d.Thm_GroundTheory_PAdicHodge_untiltInteger_mono
-- name    : GroundTheory.PAdicHodge.untiltInteger_mono
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-24T23:47:40.901855+00:00
-- url     : https://prove2.me/theorems/f52d8144-7d70-4029-ad8d-9f2decc5dde5
-- title:
--   PAdic Hodge: untilt Integer mono
-- statement:
--   The PAdic Hodge construction uses the untilt Integer mono property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/UntiltField.lean#L141-L146
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/UntiltField.lean#L141-L146

import Mathlib
import Definitions.hex_40.hex_f7.Def_GroundTheory_PAdicHodge_TiltAlgebra
import Definitions.hex_4b.hex_16.Def_GroundTheory_PAdicHodge_UntiltField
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
variable {K C : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
  [NontriviallyNormedField C] [IsUltrametricDist C] [NormedAlgebra K C]
variable {p : ℕ} [Fact p.Prime] [IsPerfectoidField K p] [IsPerfectoidField C p]
local notation "K♭" => Tilt K NormedField.valuation (normInteger K) normInteger_integers p
local notation "C♭" => Tilt C NormedField.valuation (normInteger C) normInteger_integers p
local notation "𝒪C♭" => PreTilt (normInteger C) p
local notation "θ" => WittVector.fontaineTheta (normInteger C) p

theorem GroundTheory.PAdicHodge.untiltInteger_mono {N N' : IntermediateField K♭ C♭} (h : N ≤ N') :
    untiltInteger K C p N ≤ untiltInteger K C p N' := by sorry
