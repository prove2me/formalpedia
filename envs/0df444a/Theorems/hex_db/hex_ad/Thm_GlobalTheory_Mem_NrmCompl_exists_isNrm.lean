-- Prove2me | Theorems.hex_db.hex_ad.Thm_GlobalTheory_Mem_NrmCompl_exists_isNrm
-- name    : GlobalTheory.Mem.NrmCompl.exists_isNrm
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T10:21:13.91202+00:00
-- url     : https://prove2.me/theorems/dbad13c0-cc6f-562b-a08d-716f378481a9
-- title:
--   Nrm Compl: exists is Nrm
-- statement:
--   The Nrm Compl construction uses the exists is Nrm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsIsNrm.lean#L17-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsIsNrm.lean#L17-L19

import Mathlib
import Definitions.hex_f6.hex_19.Def_Formalism_LocalToGlobal_Divisibility_QLocTied
import Definitions.hex_03.hex_44.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_HostPins
import Definitions.hex_2c.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NrmAbsOfValuationEqExp
import Definitions.hex_60.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsNrm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix NumberField IsDedekindDomain Formalism.BasicNotions Formalism.DoubleCosetMeasures Formalism.L2.Host Formalism.L2.DIV Formalism.L2.DIV.QLoc GlobalTheory.Mem.HD
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.NrmCompl

theorem GlobalTheory.Mem.NrmCompl.exists_isNrm : ∀ (L : Type) [Field L] [NumberField L] (P : HeightOneSpectrum (𝓞 L)),
    ∃ nrm : AbsoluteValue (P.adicCompletion L) ℝ, IsNrm P nrm := by sorry
