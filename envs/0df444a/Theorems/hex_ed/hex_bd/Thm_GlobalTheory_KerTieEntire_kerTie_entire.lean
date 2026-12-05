-- Prove2me | Theorems.hex_ed.hex_bd.Thm_GlobalTheory_KerTieEntire_kerTie_entire
-- name    : GlobalTheory.KerTieEntire.kerTie_entire
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T03:34:10.801478+00:00
-- url     : https://prove2.me/theorems/edbdc14d-a775-5f4e-9acb-065de527d3fe
-- title:
--   Ker Tie Entire: ker Tie entire
-- statement:
--   The Ker Tie Entire construction uses the ker Tie entire property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/KerTieEntire.lean#L12-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/KerTieEntire.lean#L12-L23

import Mathlib
import Definitions.hex_f5.hex_3b.Def_Formalism_LocalToGlobal_KernelLattices_FirstKernelLawReading
import Definitions.hex_05.hex_09.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_FormsAre
import Definitions.hex_a1.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DifferentiableSumU
import Definitions.hex_e5.hex_57.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_KerTieEntire
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Ker Formalism.L2.Forms Formalism.L2.Col Formalism.L2.DIV Formalism.HermitianLatticesTheory GlobalTheory.KerJ NumberField IsDedekindDomain Classical
open GlobalTheory GlobalTheory.KerTieEntire

theorem GlobalTheory.KerTieEntire.kerTie_entire : ∀ (D : D7) (L : SizeData₂ D) (hT : GatTies D) (Gi : G.Inst D L) (Gl : G.LatInst D) (K : G.Consts) (Y : DivX D) (cX : ExtraC) (ex : Extra D L hT Gi Gl K Y cX) (t : KerEntTied ex), ∀ u μ, ∀ i < D.R.m, ∀ c c', Differentiable ℂ ((t.O u μ).Th i c c') := by sorry
