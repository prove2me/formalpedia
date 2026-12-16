-- Prove2me | Theorems.hex_f6.hex_16.Thm_GlobalTheory_PolArc_jK_asIdeal
-- name    : GlobalTheory.PolArc.jK_asIdeal
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T10:03:34.439942+00:00
-- url     : https://prove2.me/theorems/f616e821-bfd8-518b-b3f6-5659311af46d
-- title:
--   Pol Arc: j K as Ideal
-- statement:
--   The Pol Arc construction uses the j K as Ideal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PolynomialArcHolds.lean#L17-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PolynomialArcHolds.lean#L17-L21

import Mathlib
import Definitions.hex_d8.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIntOfIsIntegral
import Definitions.hex_a8.hex_22.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPAdicArcBaseStatement
import Definitions.hex_8c.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PullbackModelArcComparisonStatement
import Definitions.hex_22.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PullbackModelArcSectionStatement
import Definitions.hex_ac.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PullbackModelArcFrameStatement
import Definitions.hex_1e.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PullbackModelArcValuationStatement
import Definitions.hex_16.hex_59.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolynomialArcHolds
import Theorems.hex_a6.hex_b3.Thm_GlobalTheory_GenericSplit_jK_asIdeal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField IsLocalRing TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R Formalism.L2.Pj
open GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.TorRef
open GlobalTheory GlobalTheory.PolArc

theorem GlobalTheory.PolArc.jK_asIdeal {R : Type} [CommRing R] [IsDomain R] (z : Sp (FractionRing R)) : (Out.jK R z).asIdeal = ⊥ := by sorry
