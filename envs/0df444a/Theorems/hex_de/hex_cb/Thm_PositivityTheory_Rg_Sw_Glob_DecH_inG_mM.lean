-- Prove2me | Theorems.hex_de.hex_cb.Thm_PositivityTheory_Rg_Sw_Glob_DecH_inG_mM
-- name    : PositivityTheory.Rg.Sw.Glob.DecH.inG_mM
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T16:53:12.764011+00:00
-- url     : https://prove2.me/theorems/decb0b66-04c4-5582-978c-2b4cc62dccfc
-- title:
--   Dec H: in G m M
-- statement:
--   The Dec H construction uses the in G m M property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/GlobalGaussLaws/Decomp.lean#L26-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/GlobalGaussLaws/Decomp.lean#L26-L32

import Definitions.hex_06.hex_4a.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_DecompB
import Definitions.hex_22.hex_06.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_Decomp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open scoped ComplexOrder
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.Glob PositivityTheory.Rg.Sw.Glob.DecH
variable {n : ℕ}

theorem PositivityTheory.Rg.Sw.Glob.DecH.inG_mM {a : Matrix (Fin n) (Fin n) ℂ} (ha : IsUnit a.det) : InG (mM a) := by sorry
