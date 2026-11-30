-- Prove2me | Theorems.hex_ef.hex_73.Thm_P2M_PI_AmpRootHaarW_nset_mul__97e1be842abf
-- name    : P2M_PI_AmpRootHaarW_nset_mul__97e1be842abf
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T13:00:45.681061+00:00
-- url     : https://prove2.me/theorems/ef734f7b-6517-5d8f-825d-dfb512dad7cd
-- title:
--   P2 M PI Amp Root Haar W nset mul  97e1be842abf: P2 M PI Amp Root Haar W nset mul  97e1be842abf
-- statement:
--   The P2 M PI Amp Root Haar W nset mul  97e1be842abf construction uses the P2 M PI Amp Root Haar W nset mul  97e1be842abf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/RootSubgroupHaar/ContinuousGS.lean#L13-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/RootSubgroupHaar/ContinuousGS.lean#L13-L45

import Definitions.hex_b7.hex_de.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RootSubgroupHaar_MatEqZeroOfSpan
import Definitions.hex_4b.hex_ea.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RootSubgroupHaar_ContinuousGS
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory
noncomputable section
open PI PI.AmpRootHaarW
open Formalism.QuantumDeterminants Formalism.MainNotions.S PI.AmpRootCommon PI.AmpRootJacW
variable {k r : ℕ}

theorem P2M_PI_AmpRootHaarW_nset_mul__97e1be842abf {a b : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ} (ha : a ∈ Nset k r)
    (hb : b ∈ Nset k r) : a * b ∈ Nset k r := by sorry

alias «PI».«AmpRootHaarW».«nset_mul'» := P2M_PI_AmpRootHaarW_nset_mul__97e1be842abf
