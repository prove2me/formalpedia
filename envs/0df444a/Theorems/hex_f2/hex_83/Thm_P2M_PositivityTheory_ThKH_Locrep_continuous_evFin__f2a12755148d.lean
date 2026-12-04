-- Prove2me | Theorems.hex_f2.hex_83.Thm_P2M_PositivityTheory_ThKH_Locrep_continuous_evFin__f2a12755148d
-- name    : P2M_PositivityTheory_ThKH_Locrep_continuous_evFin__f2a12755148d
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T13:56:42.060504+00:00
-- url     : https://prove2.me/theorems/f28365bc-0191-502d-9112-3219c5eb0926
-- title:
--   P2 M Positivity Theory Th KH Locrep continuous ev Fin  f2a12755148d: P2 M Positivity Theory Th KH Locrep continuous ev Fin  f2a12755148d
-- statement:
--   The P2 M Positivity Theory Th KH Locrep continuous ev Fin  f2a12755148d construction uses the P2 M Positivity Theory Th KH Locrep continuous ev Fin  f2a12755148d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/LocalThetaKernels/ExistsSmallSubgroups.lean#L13-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/LocalThetaKernels/ExistsSmallSubgroups.lean#L13-L14

import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_7b.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicSchrodingerTensorEqLocalOfSupportedAt
import Definitions.hex_4a.hex_f9.Def_Development_WeilBound_CoreStatements_LocalThetaKernels_ExistsSmallSubgroups
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKH PositivityTheory.ThKH.Locrep
open scoped Matrix
open NumberField IsDedekindDomain Filter Topology GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem P2M_PositivityTheory_ThKH_Locrep_continuous_evFin__f2a12755148d (v : Pl F) : Continuous (evFin F v) := by sorry

alias «PositivityTheory».«ThKH».«Locrep».«continuous_evFin'» := P2M_PositivityTheory_ThKH_Locrep_continuous_evFin__f2a12755148d
