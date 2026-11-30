-- Prove2me | Theorems.hex_e6.hex_30.Thm_P2M_GlobalTheory_InfUnitarySU_isCMExt_maxReal__342fdd9a58bd
-- name    : P2M_GlobalTheory_InfUnitarySU_isCMExt_maxReal__342fdd9a58bd
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T04:11:38.836787+00:00
-- url     : https://prove2.me/theorems/e6301a45-a414-5e3a-9935-b6a8978a912f
-- title:
--   P2 M Global Theory Inf Unitary SU is CMExt max Real  342fdd9a58bd: P2 M Global Theory Inf Unitary SU is CMExt max Real  342fdd9a58bd
-- statement:
--   The P2 M Global Theory Inf Unitary SU is CMExt max Real  342fdd9a58bd construction uses the P2 M Global Theory Inf Unitary SU is CMExt max Real  342fdd9a58bd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ArchimedeanSpecialUnitaryIso.lean#L175-L178
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ArchimedeanSpecialUnitaryIso.lean#L175-L178

import Mathlib
import Definitions.hex_e8.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHaarProd
import Definitions.hex_dc.hex_77.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsAdelicSplit
import Definitions.hex_31.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsCompactAdele
import Definitions.hex_6d.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchimedeanSpecialUnitaryIso
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Filter Topology
open scoped TensorProduct ENNReal
open GlobalTheory.TamSU GlobalTheory.SUVol GlobalTheory.UCls GlobalTheory.AdLat GlobalTheory.Published GlobalTheory.TamUnf
noncomputable section
open ReciprocityTheory.ChartRestriction.G.FD
open GlobalTheory GlobalTheory.InfUnitarySU

theorem P2M_GlobalTheory_InfUnitarySU_isCMExt_maxReal__342fdd9a58bd (E : Type) [Field E] [NumberField E] [IsCMField E] :
    Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.IsCMExt (maximalRealSubfield E) E (IsCMField.complexConj E).toAlgHom := by sorry

alias «GlobalTheory».«InfUnitarySU».«isCMExt_maxReal'» := P2M_GlobalTheory_InfUnitarySU_isCMExt_maxReal__342fdd9a58bd
