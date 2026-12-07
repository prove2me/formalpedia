-- Prove2me | Theorems.hex_ec.hex_ea.Thm_GlobalTheory_SwapSchur_linForm_eq
-- name    : GlobalTheory.SwapSchur.linForm_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T14:06:16.554194+00:00
-- url     : https://prove2.me/theorems/ecea63a5-20d6-5e32-9095-a76db8cae3c1
-- title:
--   Swap Schur: lin Form eq
-- statement:
--   The Swap Schur construction uses the lin Form eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LinearBarModelLocalTriple.lean#L107-L117
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LinearBarModelLocalTriple.lean#L107-L117

import Mathlib
import Definitions.hex_a2.hex_13.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MatchingOfParts
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_fa.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RankEqCardIffExistsFrameMatrixFirstColumnBlock
import Definitions.hex_1b.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatAtVAtStable
import Definitions.hex_f5.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SwapNegApply
import Definitions.hex_cb.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsLocIsoRefl
import Definitions.hex_53.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousAtPlace
import Definitions.hex_3d.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqSmulOfCommuteHeisenbergLinearModelSchwartzBruh
import Definitions.hex_ac.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchrodingerPreservesSchwartzBruhat
import Definitions.hex_43.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardAdelicCharacterNontrivialAtPlaces
import Definitions.hex_47.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisSliceT
import Definitions.hex_ad.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAtCoord
import Definitions.hex_fb.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalIdempotentCharacterValue
import Definitions.hex_0a.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SliceTransformSchwartzBijective
import Definitions.hex_0a.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ImportsRestExtra
import Definitions.hex_f5.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinearBarModelLocalTriple
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun
open scoped Matrix
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open scoped GlobalTheory.VacAny
noncomputable section
open GlobalTheory GlobalTheory.SwapSchur
open GlobalTheory.SwapSlice

theorem GlobalTheory.SwapSchur.linForm_eq {k : Type} [CommRing k] {m n : ℕ} (l : Matrix (Fin m) (Fin (n + n)) k →ₗ[k] k)
    (Y : Matrix (Fin m) (Fin (n + n)) k) :
    l Y = GlobalTheory.FlipMatch.pairM (splitC Y).2 (formR l) -
      GlobalTheory.FlipMatch.pairM (splitC Y).1 (formL l) := by sorry
