-- Prove2me | Theorems.hex_fe.hex_c1.Thm_GlobalTheory_PZ_TiltHyps_two_le_resCard
-- name    : GlobalTheory.PZ.TiltHyps.two_le_resCard
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T13:23:41.222234+00:00
-- url     : https://prove2.me/theorems/fec13981-3a95-599c-baa0-790f815f6612
-- title:
--   Tilt Hyps: two le res Card
-- statement:
--   The Tilt Hyps construction uses the two le res Card property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NormLeOneOfLt.lean#L14-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NormLeOneOfLt.lean#L14-L23

import Mathlib
import Definitions.hex_31.hex_4a.Def_Development_AbelianVarietyTheory_Statements_WeilDeligneCrystalline_ColmezLT
import Definitions.hex_99.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqZeroOfInAMul
import Definitions.hex_20.hex_65.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsKerPowDvd
import Definitions.hex_f8.hex_36.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NormLeOneOfMemOL
import Definitions.hex_76.hex_e9.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NDLocF
import Definitions.hex_fc.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LubinTateEndomorphismUniqueStatement
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_4e.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormLeOneOfLt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.PZ GlobalTheory.AinfK GroundTheory.LocalField.FormalGroup GlobalTheory.AcrisK GlobalTheory.Prism
open GlobalTheory GlobalTheory.PZ GlobalTheory.PZ.TiltHyps

theorem GlobalTheory.PZ.TiltHyps.two_le_resCard {l : ℕ} [Fact l.Prime] (K : FinExt l) : 2 ≤ resCard K := by sorry
