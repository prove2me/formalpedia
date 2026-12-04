-- Prove2me | Theorems.hex_f2.hex_5e.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ChainMatrices_isAuxiliaryHyperbolicPart_initialChainSpace
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.ChainMatrices.isAuxiliaryHyperbolicPart_initialChainSpace
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T11:20:07.706288+00:00
-- url     : https://prove2.me/theorems/f25eefd2-fdf5-5477-8d89-4b9f93bbab58
-- title:
--   Chain Matrices: is Auxiliary Hyperbolic Part initial Chain Space
-- statement:
--   The Chain Matrices construction uses the is Auxiliary Hyperbolic Part initial Chain Space property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/TwistedDiscreteSeries/ChainMatrices.lean#L138-L156
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/TwistedDiscreteSeries/ChainMatrices.lean#L138-L156

import Mathlib
import Definitions.hex_30.hex_4a.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksDefs
import Definitions.hex_22.hex_7b.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ChainMatrices
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links
open scoped TensorProduct
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.ChainMatrices
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}

theorem GlobalTheory.IndefiniteRowSideFullHecke.ChainMatrices.isAuxiliaryHyperbolicPart_initialChainSpace : IsAuxiliaryHeckeCharacter D 0 (fun i => if h : i < D.R.rS then D.sp.hypE ⟨i, h⟩ else 0)
    (fun i => if h : i < D.R.rS then D.sp.hypF ⟨i, h⟩ else 0) D.sp.zm := by sorry
