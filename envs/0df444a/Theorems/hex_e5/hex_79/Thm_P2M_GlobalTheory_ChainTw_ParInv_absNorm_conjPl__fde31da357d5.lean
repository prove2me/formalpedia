-- Prove2me | Theorems.hex_e5.hex_79.Thm_P2M_GlobalTheory_ChainTw_ParInv_absNorm_conjPl__fde31da357d5
-- name    : P2M_GlobalTheory_ChainTw_ParInv_absNorm_conjPl__fde31da357d5
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T17:43:16.574358+00:00
-- url     : https://prove2.me/theorems/e57980ad-6570-5a65-9785-dda524f229b8
-- title:
--   P2 M Global Theory Chain Tw Par Inv abs Norm conj Pl  fde31da357d5: P2 M Global Theory Chain Tw Par Inv abs Norm conj Pl  fde31da357d5
-- statement:
--   The P2 M Global Theory Chain Tw Par Inv abs Norm conj Pl  fde31da357d5 construction uses the P2 M Global Theory Chain Tw Par Inv abs Norm conj Pl  fde31da357d5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ConjPlNeOfIsSplit.lean#L36-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ConjPlNeOfIsSplit.lean#L36-L39

import Mathlib
import Definitions.hex_b7.hex_17.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsLevMeas
import Definitions.hex_6a.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_UpNeNSOfUpNe
import Definitions.hex_48.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIsSplitChartOfBasis
import Definitions.hex_b8.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOverBoth
import Definitions.hex_18.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsDualFamilyOfIsLattice
import Definitions.hex_fc.hex_ed.Def_Development_AbelianVarietyTheory_Definitions_Foundations_T2SpaceAdeleRing
import Definitions.hex_15.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FirstMemberParameterInvOfChainParameterInvStatement
import Definitions.hex_24.hex_38.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ConjPlNeOfIsSplit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open scoped TensorProduct InnerProductSpace ComplexConjugate
open GlobalTheory.ChainOnto GlobalTheory.ChainTw
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.ChainTw GlobalTheory.ChainTw.ParInv
variable {D : D7}

theorem P2M_GlobalTheory_ChainTw_ParInv_absNorm_conjPl__fde31da357d5 (P : HeightOneSpectrum (𝓞 D.host.E)) :
    Ideal.absNorm (Formalism.DivisionValues.conjPl P).asIdeal = Ideal.absNorm P.asIdeal := by sorry

alias «GlobalTheory».«ChainTw».«ParInv».«absNorm_conjPl'» := P2M_GlobalTheory_ChainTw_ParInv_absNorm_conjPl__fde31da357d5
