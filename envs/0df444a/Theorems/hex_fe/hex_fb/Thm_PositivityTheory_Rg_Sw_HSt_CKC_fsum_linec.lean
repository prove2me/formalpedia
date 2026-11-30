-- Prove2me | Theorems.hex_fe.hex_fb.Thm_PositivityTheory_Rg_Sw_HSt_CKC_fsum_linec
-- name    : PositivityTheory.Rg.Sw.HSt.CKC.fsum_linec
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T05:17:24.409675+00:00
-- url     : https://prove2.me/theorems/fefb9c52-96b5-5e5a-b461-4d8f35c836f8
-- title:
--   CKC: fsum linec
-- statement:
--   The CKC construction uses the fsum linec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/CayleyCosetSums/FderivDeterminantPowerColumnNeg.lean#L121-L128
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/CayleyCosetSums/FderivDeterminantPowerColumnNeg.lean#L121-L128

import Mathlib
import Definitions.hex_f1.hex_83.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AnalyticDeterminants_CayleyK
import Definitions.hex_05.hex_5b.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_CayleyCosetSums_CruxSt
import Definitions.hex_05.hex_ec.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_CayleyCosetSums_FderivDeterminantPowerColumnNeg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Filter Topology
open scoped ContDiff
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.HSt PositivityTheory.Rg.Sw.HSt.CKC
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open PositivityTheory.Rg.Sw.LVs PositivityTheory.Rg.Sw.LVs.CK
variable {N : ℕ}

theorem PositivityTheory.Rg.Sw.HSt.CKC.fsum_linec (t : ℂ) (c k0 : Fin N) (y : Matrix (Fin N) (Fin (N + 1)) ℂ) (s : ℂ) :
    fsumc t c (y + s • Matrix.single k0 0 1) =
      fsumc t c y - s * fderiv ℂ (Hc N t) (piF y) (Matrix.single k0 c 1) := by sorry
