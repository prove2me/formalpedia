-- Prove2me | Theorems.hex_de.hex_bf.Thm_GlobalTheory_ZariskiConn_range_thick
-- name    : GlobalTheory.ZariskiConn.range_thick
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T15:23:53.431656+00:00
-- url     : https://prove2.me/theorems/debf9d94-1210-5604-b60c-1efe598820e3
-- title:
--   Zariski Conn: range thick
-- statement:
--   The Zariski Conn construction uses the range thick property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ZariskiConnectednessIsPreconnectedFibreAffine.lean#L32-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ZariskiConnectednessIsPreconnectedFibreAffine.lean#L32-L53

import Mathlib
import Definitions.hex_8f.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormalAlgebraisationMorphisms
import Definitions.hex_3a.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHomSpecProdSelfPreimageEqClopen
import Definitions.hex_c7.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HomExtSpecProdSelfOfBasicOpenPreimageEq
import Definitions.hex_cc.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsIsoAppTopOfIsPullbackOfSurjective
import Definitions.hex_c5.hex_85.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsNoetherianRingAdicCompletionOfNoetherian
import Definitions.hex_9d.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StalkGenerizationGermCompat
import Definitions.hex_ad.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ZariskiConnectednessIsPreconnectedFibreAffine
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_9f.hex_01.Thm_GlobalTheory_BundleExt_range_thick
import Theorems.hex_4f.hex_67.Thm_GlobalTheory_FormalExt_range_thick
import Theorems.hex_86.hex_2e.Thm_GlobalTheory_HermLB_IsArithHeight_closedPoint
import Theorems.hex_de.hex_65.Thm_GlobalTheory_KS_AdjDlog_thick
import Theorems.hex_17.hex_8c.Thm_GlobalTheory_KS_InvHom_thick
import Theorems.hex_9a.hex_c3.Thm_GlobalTheory_Mean4O_TieArOn_thick

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing
open ReciprocityTheory.ChartRestriction.G.Out GlobalTheory.AlgConn
open GlobalTheory GlobalTheory.ZariskiConn

theorem GlobalTheory.ZariskiConn.range_thick (O : Type) [CommRing O] [IsLocalRing O] (n : ℕ) :
    Set.range (thick O (maximalIdeal O) n) = {closedPoint O} := by sorry
