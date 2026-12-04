-- Prove2me | Theorems.hex_fe.hex_84.Thm_P2M_GroundTheory_PAdicHodge_SenTateChar_nrm_lt_nrm_iff_norm_lt__f28ae46f950a
-- name    : P2M_GroundTheory_PAdicHodge_SenTateChar_nrm_lt_nrm_iff_norm_lt__f28ae46f950a
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T15:46:11.168027+00:00
-- url     : https://prove2.me/theorems/fe8478e5-8f46-52f3-8d73-cafbd14a8310
-- title:
--   P2 M Ground Theory PAdic Hodge Sen Tate Char nrm lt nrm iff norm lt  f28ae46f950a: P2 M Ground Theory PAdic Hodge Sen Tate Char nrm lt nrm iff norm lt  f28ae46f950a
-- statement:
--   The P2 M Ground Theory PAdic Hodge Sen Tate Char nrm lt nrm iff norm lt  f28ae46f950a construction uses the P2 M Ground Theory PAdic Hodge Sen Tate Char nrm lt nrm iff norm lt  f28ae46f950a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/SenTateCharTrace.lean#L27-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/SenTateCharTrace.lean#L27-L28

import Mathlib
import Definitions.hex_fe.hex_77.Def_GroundTheory_PAdicHodge_SenTateCharLevels
import Definitions.hex_6c.hex_f8.Def_GroundTheory_PAdicHodge_SenTateCharStep
import Definitions.hex_52.hex_3c.Def_GroundTheory_PAdicHodge_SenTateCharClosure
import Definitions.hex_ad.hex_a5.Def_GroundTheory_PAdicHodge_SenTateCharTrace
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
open CyclNorms GroundTheory.LocalField ValuativeRel
variable {p : ℕ} [hp : Fact p.Prime]
variable {K : IntermediateField ℚ_[p] (PadicAlgCl p)} [FiniteDimensional ℚ_[p] K]
  {η : Gal(PadicAlgCl p/K) →* ℤ_[p]ˣ}

theorem P2M_GroundTheory_PAdicHodge_SenTateChar_nrm_lt_nrm_iff_norm_lt__f28ae46f950a (x y : PadicAlgCl p) : nrm K x < nrm K y ↔ ‖x‖ < ‖y‖ := by sorry

alias «GroundTheory».«PAdicHodge».«SenTateChar».«nrm_lt_nrm_iff_norm_lt'» := P2M_GroundTheory_PAdicHodge_SenTateChar_nrm_lt_nrm_iff_norm_lt__f28ae46f950a
