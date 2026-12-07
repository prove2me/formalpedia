-- Prove2me | Theorems.hex_df.hex_51.Thm_GlobalTheory_AdmDepthZero_main
-- name    : GlobalTheory.AdmDepthZero.main
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-05T19:54:15.452429+00:00
-- url     : https://prove2.me/theorems/df51b0e6-b35f-5ab2-82f7-8ef2038cf1fa
-- title:
--   Adm Depth Zero: main
-- statement:
--   The Adm Depth Zero construction uses the main property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/DepthZeroAdmissibleAllPendingData.lean#L8-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/DepthZeroAdmissibleAllPendingData.lean#L8-L19

import Mathlib
import Definitions.hex_48.hex_de.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_CoeffRingsHaveRootsOfUnity
import Definitions.hex_9f.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PrimitiveCentralIdempotentEqSimpleRepIdempotentStatement
import Definitions.hex_5b.hex_78.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DepthZeroAdmissibleAllPendingData
import Theorems.hex_50.hex_59.Thm_GlobalTheory_PrimCentIdem_main
import Theorems.hex_e7.hex_cf.Thm_GlobalTheory_UnimodularLatticeLemma_main

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations Formalism.L2 NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module Polynomial GlobalTheory.Pass GlobalTheory.PendOf
open GlobalTheory GlobalTheory.AdmDepthZero

theorem GlobalTheory.AdmDepthZero.main : ∀ (D : D7) (P : PairedCharacterCondition.Pend D), PairedCharacterCondition.RT.AdmDepthZeroTypes (D := D) → PairedCharacterCondition.admDZ P := by sorry
