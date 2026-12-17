-- Prove2me | Theorems.hex_e3.hex_4b.Thm_P2M_GlobalTheory_KerJ_ColSideHyp_plc_dvd_iff__613179feb542
-- name    : P2M_GlobalTheory_KerJ_ColSideHyp_plc_dvd_iff__613179feb542
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T05:15:46.507485+00:00
-- url     : https://prove2.me/theorems/e34bf632-5a14-56c0-97d0-a79905ea5a4f
-- title:
--   P2 M Global Theory Ker J Col Side Hyp plc dvd iff  613179feb542: P2 M Global Theory Ker J Col Side Hyp plc dvd iff  613179feb542
-- statement:
--   The P2 M Global Theory Ker J Col Side Hyp plc dvd iff  613179feb542 construction uses the P2 M Global Theory Ker J Col Side Hyp plc dvd iff  613179feb542 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/KernelEntriesHypOfColumnSideProperties.lean#L14-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/KernelEntriesHypOfColumnSideProperties.lean#L14-L17

import Mathlib
import Definitions.hex_81.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsEntC
import Definitions.hex_3b.hex_91.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ThetaZJetsThree
import Definitions.hex_ee.hex_a4.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ExistsConstantCoeffOne
import Definitions.hex_99.hex_73.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsRepDict
import Definitions.hex_6c.hex_14.Def_Formalism_LocalToGlobal_InertKernelTheory_GenusOneModelExistsLattice
import Definitions.hex_86.hex_9c.Def_Formalism_LocalToGlobal_InertKernelTheory_StatementJets
import Definitions.hex_dc.hex_5b.Def_Formalism_LocalToGlobal_InertKernelTheory_StatementAlgT
import Definitions.hex_90.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_KernelEntriesHypOfHeckeCharacterConditionsStatement
import Definitions.hex_f3.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_KernelEntriesHypOfColumnSideProperties
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Ker Formalism.L2.Col Formalism.L2.DIV
open GlobalTheory GlobalTheory.KerJ GlobalTheory.KerJ.ColSideHyp

theorem P2M_GlobalTheory_KerJ_ColSideHyp_plc_dvd_iff__613179feb542 {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F)) (n : ℕ) :
    Formalism.EigenvalueLevelCeiling.plc v ∣ n ↔ (n : 𝓞 F) ∈ v.asIdeal := by sorry

alias «GlobalTheory».«KerJ».«ColSideHyp».«plc_dvd_iff'» := P2M_GlobalTheory_KerJ_ColSideHyp_plc_dvd_iff__613179feb542
