-- Prove2me | Theorems.hex_de.hex_6d.Thm_PositivityTheory_SiegelWeilFormula_Densx_tprod_mem_nnRealSet
-- name    : PositivityTheory.SiegelWeilFormula.Densx.tprod_mem_nnRealSet
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T19:22:12.755019+00:00
-- url     : https://prove2.me/theorems/de6d9448-c67f-50f7-b5c4-42ff4098a2bd
-- title:
--   Densx: tprod mem nn Real Set
-- statement:
--   The Densx construction uses the tprod mem nn Real Set property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/SiegelDensities/TprodMemNnRealSet.lean#L33-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/SiegelDensities/TprodMemNnRealSet.lean#L33-L37

import Definitions.hex_a1.hex_2b.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_SiegelDensities_SWMeasCAll
import Definitions.hex_8e.hex_25.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_SiegelDensities_TprodMemNnRealSet
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.Densx
open NumberField IsDedekindDomain Topology Filter

theorem PositivityTheory.SiegelWeilFormula.Densx.tprod_mem_nnRealSet {ι : Type} (f : ι → ℂ) (hf : ∀ i, f i ∈ nnRealSet) : ∏' i, f i ∈ nnRealSet := by sorry
