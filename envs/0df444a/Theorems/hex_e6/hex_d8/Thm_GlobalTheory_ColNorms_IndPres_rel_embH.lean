-- Prove2me | Theorems.hex_e6.hex_d8.Thm_GlobalTheory_ColNorms_IndPres_rel_embH
-- name    : GlobalTheory.ColNorms.IndPres.rel_embH
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T00:03:14.880537+00:00
-- url     : https://prove2.me/theorems/e6d8b593-2fc2-51b2-8200-a25510126353
-- title:
--   Ind Pres: rel emb H
-- statement:
--   The Ind Pres construction uses the rel emb H property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CosetIndicatorThetaTorsionTranslates.lean#L152-L157
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CosetIndicatorThetaTorsionTranslates.lean#L152-L157

import Mathlib
import Definitions.hex_ae.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CosetRefinement
import Definitions.hex_d1.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelIndexOfLeNsmul
import Definitions.hex_c5.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalPoints
import Definitions.hex_f2.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianLatticeTransportPreservesSelfDual
import Definitions.hex_6c.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IdealPeriodLatticeOfCurveDatum
import Definitions.hex_d6.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_InducedTypeThetaGenusOnePermutes
import Definitions.hex_8a.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CosetIndicatorThetaTorsionTranslates
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker GlobalTheory.IndefiniteRowSideFullHecke.PlaceLogThetaBounds GlobalTheory.ColNorms
open scoped ComplexOrder
noncomputable section
open GlobalTheory GlobalTheory.ColNorms GlobalTheory.ColNorms.IndPres
open Formalism.L2.Th1.H
variable {D : D7} {X : Fields} (s : Seam D X) {a b : ℕ}

theorem GlobalTheory.ColNorms.IndPres.rel_embH (hs : s.Ok) (cc : Ideal (𝓞 D.host.K)) (dl : ℂ) (x : HomE X.E a b) :
    rel s (embH (X.embC s.σ₀) dl x) =
      dl • TaylorLogMetric.embV D (TaylorLogMetric.tor0 D cc dl) (Matrix.of fun i j => s.iE (x (Pi.single j 1) i)) := by sorry
