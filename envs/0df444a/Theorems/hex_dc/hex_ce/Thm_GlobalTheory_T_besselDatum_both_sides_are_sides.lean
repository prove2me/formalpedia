-- Prove2me | Theorems.hex_dc.hex_ce.Thm_GlobalTheory_T_besselDatum_both_sides_are_sides
-- name    : GlobalTheory.T.besselDatum_both_sides_are_sides
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-02T18:06:24.603883+00:00
-- url     : https://prove2.me/theorems/dcce9f9c-bb21-591e-acf6-892d831e2703
-- title:
--   T: bessel Datum both sides are sides
-- statement:
--   The T construction uses the bessel Datum both sides are sides property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/BesselDatumBothSidesAreSidesStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/BesselDatumBothSidesAreSidesStatement.lean#L8-L9

import Mathlib
import Definitions.hex_5b.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_BesselDatumBothSidesAreSides
import Definitions.hex_cd.hex_92.Def_Development_AbelianVarietyTheory_Definitions_Jets_SideFam
import Definitions.hex_09.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPr
import Definitions.hex_87.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_BesselDatumBothSidesAreSidesStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open BranchingSupport Formalism.FourierDecayAlt Formalism.FourierDecayAlt.ThreeDimData Matrix MeasureTheory Finset
open scoped InnerProductSpace ENNReal
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.besselDatum_both_sides_are_sides : ∀ (k r : ℕ) (Wp : Type) [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [CompleteSpace Wp] [FiniteDimensional ℂ Wp] (Wq : Type) [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [CompleteSpace Wq] [FiniteDimensional ℂ Wq] (D : B.RealPlaceData k r Wp Wq) (u u' : ℕ → ℝ), Q.IsType k r D.z D.π u → Q.IsType k r D.z' D.π' u' → ∃ νq νq', SideG k r D.z D.π u D.μW D.μN D.μG νq ∧ SideG k r D.z' D.π' u' D.μW' D.μN D.μG νq' := by sorry
