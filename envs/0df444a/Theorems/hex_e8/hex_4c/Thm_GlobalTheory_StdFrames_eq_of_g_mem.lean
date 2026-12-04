-- Prove2me | Theorems.hex_e8.hex_4c.Thm_GlobalTheory_StdFrames_eq_of_g_mem
-- name    : GlobalTheory.StdFrames.eq_of_g_mem
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T03:34:58.31495+00:00
-- url     : https://prove2.me/theorems/e84c43a2-5eb9-5035-808f-d24c8c3ea253
-- title:
--   Std Frames: eq of g mem
-- statement:
--   The Std Frames construction uses the eq of g mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsDecompChainSpaceDefiniteAddNormalFrame.lean#L213-L218
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsDecompChainSpaceDefiniteAddNormalFrame.lean#L213-L218

import Mathlib
import Definitions.hex_22.hex_7b.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ChainMatrices
import Definitions.hex_68.hex_28.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LatSelfDualOfUnimod
import Definitions.hex_94.hex_98.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsDecompChainSpaceDefiniteAddNormalFrame
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links
open scoped TensorProduct
open GlobalTheory GlobalTheory.StdFrames
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.IndefiniteRowSideFullHecke.ChainMatrices GlobalTheory.IdemSupport Formalism.IndefR.Datum Formalism.L2.NTheta GlobalTheory.NormSum.AdLattice Formalism.L2.Herm
variable {D : D7}

theorem GlobalTheory.StdFrames.eq_of_g_mem {l l' : Fin 2} {Q : Pl D.host.E} (h : (D.host.g l : 𝓞 D.host.E) ∈ Q.asIdeal)
    (h' : (D.host.g l' : 𝓞 D.host.E) ∈ Q.asIdeal) : l = l' := by sorry
