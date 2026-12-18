-- Prove2me | Theorems.hex_e1.hex_e1.Thm_GlobalTheory_T_kernelSite_latticeTuplePairs_admissible
-- name    : GlobalTheory.T.kernelSite_latticeTuplePairs_admissible
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-18T01:20:59.41281+00:00
-- url     : https://prove2.me/theorems/e1e1edeb-b9de-57f2-8c3f-098d3452fb2a
-- title:
--   T: kernel Site lattice Tuple Pairs admissible
-- statement:
--   The T construction uses the kernel Site lattice Tuple Pairs admissible property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/KernelSiteLatticeTuplePairsAdmissibleStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/KernelSiteLatticeTuplePairsAdmissibleStatement.lean#L8-L9

import Mathlib
import Definitions.hex_7f.hex_af.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_KernelSiteLatticeTuplePairsAdmissible
import Definitions.hex_3c.hex_42.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_JointCmpEmbeddingY
import Definitions.hex_4f.hex_41.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ModelsOK
import Definitions.hex_aa.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_ValidForConstructedPointClassesEventuallyWorking
import Definitions.hex_c7.hex_de.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_KernelSiteLatticeTuplePairsAdmissibleStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.G.KAat Formalism.MainNotions.G.CmpJ Formalism.L2.Ker Formalism.L2.G.Pend Formalism.L2.KerInert GlobalTheory.TwV
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.kernelSite_latticeTuplePairs_admissible : AllSites (fun {D L hT Gi Gl Kc Dx cX ex u μ w hg Lv I H X} [Fact (D.what₂.places.resChar w).Prime] {std t J} S => J.Dict std → S.Pair) := by sorry
