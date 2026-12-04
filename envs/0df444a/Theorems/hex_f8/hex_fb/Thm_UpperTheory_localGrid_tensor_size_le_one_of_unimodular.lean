-- Prove2me | Theorems.hex_f8.hex_fb.Thm_UpperTheory_localGrid_tensor_size_le_one_of_unimodular
-- name    : UpperTheory.localGrid_tensor_size_le_one_of_unimodular
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T17:58:52.170553+00:00
-- url     : https://prove2.me/theorems/f8fbad0a-fec7-5d47-86ed-d56b3950e993
-- title:
--   Upper Theory: local Grid tensor size le one of unimodular
-- statement:
--   The Upper Theory construction uses the local Grid tensor size le one of unimodular property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/LocalGridTensorSizeLeOneOfUnimodular.lean#L120-L126
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/LocalGridTensorSizeLeOneOfUnimodular.lean#L120-L126

import Mathlib
import Definitions.hex_c6.hex_4a.Def_Development_AutomorphicArithmetic_LocalEmbeddings_ArchSz
import Definitions.hex_e8.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GridGivenPathTensorMemSubfield
import Definitions.hex_6a.hex_ec.Def_Development_AutomorphicArithmetic_DivisorFrames_LocalGridTensorSizeLeOneOfUnimodular
import Theorems.hex_be.hex_82.Thm_GlobalTheory_AmpleLocal_Gen_loc
import Theorems.hex_4f.hex_62.Thm_GlobalTheory_FibreFlat_FlatOver_tensor
import Theorems.hex_44.hex_65.Thm_GlobalTheory_IsAmpleLB_tensor
import Theorems.hex_1c.hex_94.Thm_GlobalTheory_IsQuasiRegularSeq_tensor
import Theorems.hex_a2.hex_2e.Thm_GlobalTheory_KuennethOne_loc
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.SplitFlip GlobalTheory.SplitWeil GlobalTheory.ConjSize
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField borelKw borelSpaceKw

theorem UpperTheory.localGrid_tensor_size_le_one_of_unimodular :
    ∀ {D : D7} {T : Type} {L : LevCh D T} {sc : Consts} {G : GridData L sc} {K : Type} [Field K] (ι τ : K →+* ℂ) (B : Frames G) (t : T) (Φ : G.Datum) (w : Pl D.host.E), (∀ j x, Un ι τ ((L.C.mu0 j).loc w x : ℂ)) → (∀ x, Un ι τ ((L.xiH t).loc w x : ℂ)) → ∀ z : (locGrid G t w).Args, Sz ι τ ((givenStage t w B Φ).tensor z) 1 := by sorry
