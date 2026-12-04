-- Prove2me | Theorems.hex_f4.hex_5b.Thm_GlobalTheory_DefiniteBC_hasWeightAt_conjugate
-- name    : GlobalTheory.DefiniteBC.hasWeightAt_conjugate
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T12:33:51.310738+00:00
-- url     : https://prove2.me/theorems/f45b27de-4311-58b1-bb87-22ff87dbefd5
-- title:
--   Definite BC: has Weight At conjugate
-- statement:
--   The Definite BC construction uses the has Weight At conjugate property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsSplitAtOfIsSplitPl.lean#L142-L153
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsSplitAtOfIsSplitPl.lean#L142-L153

import Mathlib
import Definitions.hex_04.hex_30.Def_Formalism_LocalToGlobal_ProjectiveLattices_UnramBridgeHolds
import Definitions.hex_3c.hex_7a.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_BaseChangeDistinctness
import Definitions.hex_e1.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BaseChangeDefiniteUnitary_20665dd4fcc731d3
import Definitions.hex_89.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqOfNodupSumMultisetOfEq
import Definitions.hex_07.hex_45.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsIrreducibleIffOfLinearEquiv
import Definitions.hex_27.hex_18.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DualIsoDetGenMNeZero
import Definitions.hex_7d.hex_48.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HostCmData
import Definitions.hex_1e.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsSplitAtOfIsSplitPl
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix
open GlobalTheory.CuspRep GlobalTheory.PRep GlobalTheory.UnitaryBC Formalism.BasicNotions Formalism.MainNotions.N
open GlobalTheory GlobalTheory.DefiniteBC
open GlobalTheory.Branching GlobalTheory.ValCmp
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}

theorem GlobalTheory.DefiniteBC.hasWeightAt_conjugate (hn : 1 ≤ n) {π : Submodule ℂ (UA E n → ℂ)} {τ : E →+* ℂ} {lam : DomWeight n}
    (h : HasWeightAt π τ lam) : HasWeightAt π (ComplexEmbedding.conjugate τ) lam.dual := by sorry
