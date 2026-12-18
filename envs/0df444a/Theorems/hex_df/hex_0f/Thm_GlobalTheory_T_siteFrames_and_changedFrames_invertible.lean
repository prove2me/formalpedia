-- Prove2me | Theorems.hex_df.hex_0f.Thm_GlobalTheory_T_siteFrames_and_changedFrames_invertible
-- name    : GlobalTheory.T.siteFrames_and_changedFrames_invertible
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-18T00:03:11.742205+00:00
-- url     : https://prove2.me/theorems/df0f30a4-f1c4-5095-afb6-10a6c0f43a0a
-- title:
--   T: site Frames and changed Frames invertible
-- statement:
--   The T construction uses the site Frames and changed Frames invertible property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/SiteFramesAndChangedFramesInvertibleStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/SiteFramesAndChangedFramesInvertibleStatement.lean#L7-L8

import Mathlib
import Definitions.hex_b3.hex_94.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SiteFramesAndChangedFramesInvertible
import Definitions.hex_b3.hex_55.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_Reframe
import Definitions.hex_9b.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SiteFramesAndChangedFramesInvertibleStatement
import Theorems.hex_7e.hex_dc.Thm_Formalism_MainNotions_G_SymmetricFormBlocks_fd

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Formalism.L2.G.Pend Formalism.MainNotions Formalism.L2.Ker Formalism.L2.PairingIndexBounds.F Formalism.L2.KerInert Formalism.UG Formalism.MainNotions.G.KAat Formalism.MainNotions.G.CmpJ Formalism.L2.Forms Formalism.L2.KerInert.SecondKernelInstances Formalism.L2.KerInert.SecondKernelSeries Formalism.L2.KerInert.QuadraticBaseChangeGL3 Formalism.L2.KerInert.SecondKernelDifference Formalism.L2.KerInert.SecondKernelHermitian GlobalTheory.TwU GlobalTheory.TwV GlobalTheory.TwV.DelB TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.siteFrames_and_changedFrames_invertible : AllSites (fun {D L hT Gi Gl Kc Dx cX ex u μ w hg Lv I H X} [Fact (D.what₂.places.resChar w).Prime] {std t J} S => FrInv (J.fd std) ∧ ∀ d : Dec J std, FrInv d.fd2) := by sorry
