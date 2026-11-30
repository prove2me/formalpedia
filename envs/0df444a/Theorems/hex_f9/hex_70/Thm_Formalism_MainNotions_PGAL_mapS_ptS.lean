-- Prove2me | Theorems.hex_f9.hex_70.Thm_Formalism_MainNotions_PGAL_mapS_ptS
-- name    : Formalism.MainNotions.PGAL.mapS_ptS
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T07:08:53.84366+00:00
-- url     : https://prove2.me/theorems/f970051c-0839-5b08-97fc-c273957cc9b9
-- title:
--   PGAL: map S pt S
-- statement:
--   The PGAL construction uses the map S pt S property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/GoodPartEigenspaceKernelSplitting.lean#L380-L393
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/GoodPartEigenspaceKernelSplitting.lean#L380-L393

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_05.hex_0d.Def_P2M_Def_Formalism_LocalRingCardinality_DataParams__2f04736ecd6a9218
import Definitions.hex_aa.hex_52.Def_Formalism_LocalRingCardinality_DataDIV
import Definitions.hex_80.hex_09.Def_Formalism_LocalRingCardinality_DataDIVDefs
import Definitions.hex_15.hex_69.Def_Formalism_LocalRingCardinality_DataIdx
import Definitions.hex_3e.hex_dd.Def_Formalism_LocalRingCardinality_DataKap
import Definitions.hex_d3.hex_68.Def_Formalism_LocalRingCardinality_DataAmbForm
import Definitions.hex_bc.hex_87.Def_Formalism_LocalRingCardinality_DataRRMetric
import Definitions.hex_15.hex_cd.Def_Formalism_SharpRestriction_Divisibility_InnerProductFormulaField
import Definitions.hex_14.hex_c9.Def_Formalism_SharpRestriction_Divisibility_GoodPartEigenspaceKernelSplitting
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.PGAL
open Formalism.BasicNotions NumberField
attribute [instance] CjDat.iMt CjDat.iMti CjDat.iMtf CjDat.iMj CjDat.iMji CjDat.iMjf
variable {K : Type} [Field K] [NumberField K] [StarRing K]

theorem Formalism.MainNotions.PGAL.mapS_ptS (A B : HLat K) (hA : ∀ v, IsUnit (A.X v).det) (s : K →+* ℂ) (φ : A.V →ₗ[K] B.V) (x : A.V) :
    mapS A B s φ (ptS A s x) = ptS B s (φ x) := by sorry
